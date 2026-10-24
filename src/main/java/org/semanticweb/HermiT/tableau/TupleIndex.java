/* Copyright 2008, 2009, 2010 by the Oxford University Computing Laboratory

   This file is part of HermiT.

   HermiT is free software: you can redistribute it and/or modify
   it under the terms of the GNU Lesser General Public License as published by
   the Free Software Foundation, either version 3 of the License, or
   (at your option) any later version.

   HermiT is distributed in the hope that it will be useful,
   but WITHOUT ANY WARRANTY; without even the implied warranty of
   MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
   GNU Lesser General Public License for more details.

   You should have received a copy of the GNU Lesser General Public License
   along with HermiT.  If not, see <http://www.gnu.org/licenses/>.
*/
package org.semanticweb.HermiT.tableau;

import java.io.Serializable;
import java.util.Arrays;

/**
 * An index of the tuples of an extension table: a trie over the objects of the tuples, in the order
 * of the indexing sequence, whose leaves hold the indexes of the tuples.
 *
 * The nodes of the trie are kept in flat arrays, and the child of a node for an object is found in a
 * hash table with open addressing (linear probing) that holds each node next to its parent. With
 * nodes in pages and buckets that chained the nodes, looking up and adding tuples took more than
 * half of the time of the calculus. The children of a node form a list, newest first, which
 * retrievals go through, so they find the tuples in the same order as before.
 */
final class TupleIndex implements Serializable {
    private static final long serialVersionUID=-4284072092430590905L;

    protected static final int NODE_PARENT=0;
    protected static final int NODE_FIRST_CHILD=1;
    /** a leaf has no children, so this component holds its tuple index */
    protected static final int NODE_TUPLE_INDEX=1;
    protected static final int NODE_PREVIOUS_SIBLING=2;
    /** also links the free nodes */
    protected static final int NODE_NEXT_SIBLING=3;
    protected static final int NODE_SIZE=4;
    protected static final int INITIAL_NODES=1024;
    protected static final int INITIAL_TABLE_LENGTH=32;
    /** the hash table is at most this full */
    protected static final float LOAD_FACTOR=0.5f;

    protected final int[] m_indexingSequence;
    /** NODE_SIZE components for each node */
    protected int[] m_nodes;
    /** the object of each node */
    protected Object[] m_objects;
    /** the first free node, or -1 */
    protected int m_firstFreeNode;
    /** the number of nodes taken from the arrays */
    protected int m_afterLastNode;
    protected int m_root;
    /** for each slot, its node plus one, or 0 if the slot is empty */
    protected int[] m_tableNodes;
    /** for each slot, the parent of its node */
    protected int[] m_tableParents;
    /** the length of the table minus one; the length is a power of two */
    protected int m_tableMask;
    protected int m_resizeThreshold;
    /** the number of nodes in the table, i.e. all but the root */
    protected int m_numberOfNodes;

    public TupleIndex(int[] indexingSequence) {
        m_indexingSequence=indexingSequence;
        m_nodes=new int[INITIAL_NODES*NODE_SIZE];
        m_objects=new Object[INITIAL_NODES];
        clear();
    }
    public int sizeInMemoy() {
        return m_nodes.length*4+m_objects.length*4+m_tableNodes.length*8;
    }
    public int[] getIndexingSequence() {
        return m_indexingSequence;
    }
    public void clear() {
        Arrays.fill(m_objects,0,m_afterLastNode,null);
        m_firstFreeNode=-1;
        m_afterLastNode=0;
        // sized for as many nodes as before: a model of a large ABox is built again and again, e.g.
        // for every test from scratch, and growing the table from the start each time took a tenth of it
        int length=INITIAL_TABLE_LENGTH;
        while (length*LOAD_FACTOR<=m_numberOfNodes && length<0x40000000)
            length*=2;
        if (m_tableNodes!=null && m_tableNodes.length==length)
            Arrays.fill(m_tableNodes,0);
        else {
            m_tableNodes=new int[length];
            m_tableParents=new int[length];
        }
        m_tableMask=length-1;
        m_resizeThreshold=(int)(length*LOAD_FACTOR);
        m_numberOfNodes=0;
        m_root=newNode(-1,-1,null);
    }
    public int addTuple(Object[] tuple,int potentialTupleIndex) {
        int node=m_root;
        for (int position=0;position<m_indexingSequence.length;position++)
            node=getChildNodeAddIfNecessary(node,tuple[m_indexingSequence[position]]);
        int start=node*NODE_SIZE;
        int tupleIndex=m_nodes[start+NODE_TUPLE_INDEX];
        if (tupleIndex==-1) {
            m_nodes[start+NODE_TUPLE_INDEX]=potentialTupleIndex;
            return potentialTupleIndex;
        }
        else
            return tupleIndex;
    }
    public int getTupleIndex(Object[] tuple) {
        int node=m_root;
        for (int position=0;position<m_indexingSequence.length;position++) {
            node=getChildNode(node,tuple[m_indexingSequence[position]]);
            if (node==-1)
                return -1;
        }
        return m_nodes[node*NODE_SIZE+NODE_TUPLE_INDEX];
    }
    public int removeTuple(Object[] tuple) {
        int leaf=m_root;
        for (int position=0;position<m_indexingSequence.length;position++) {
            leaf=getChildNode(leaf,tuple[m_indexingSequence[position]]);
            if (leaf==-1)
                return -1;
        }
        int tupleIndex=m_nodes[leaf*NODE_SIZE+NODE_TUPLE_INDEX];
        int node=m_nodes[leaf*NODE_SIZE+NODE_PARENT];
        removeNode(leaf);
        while (node!=m_root && m_nodes[node*NODE_SIZE+NODE_FIRST_CHILD]==-1) {
            int parent=m_nodes[node*NODE_SIZE+NODE_PARENT];
            removeNode(node);
            node=parent;
        }
        return tupleIndex;
    }
    protected static int hash(Object object,int parent) {
        int hashCode=object.hashCode()*0x9E3779B9+parent*0x85EBCA6B;
        hashCode^=(hashCode>>>16);
        hashCode*=0x7FEB352D;
        hashCode^=(hashCode>>>15);
        return hashCode;
    }
    protected int getChildNode(int parent,Object object) {
        int slot=hash(object,parent)&m_tableMask;
        while (true) {
            int child=m_tableNodes[slot]-1;
            if (child==-1)
                return -1;
            if (m_tableParents[slot]==parent) {
                Object childObject=m_objects[child];
                if (childObject==object || object.equals(childObject))
                    return child;
            }
            slot=(slot+1)&m_tableMask;
        }
    }
    protected int getChildNodeAddIfNecessary(int parent,Object object) {
        int hashCode=hash(object,parent);
        int slot=hashCode&m_tableMask;
        while (true) {
            int child=m_tableNodes[slot]-1;
            if (child==-1)
                break;
            if (m_tableParents[slot]==parent) {
                Object childObject=m_objects[child];
                if (childObject==object || object.equals(childObject))
                    return child;
            }
            slot=(slot+1)&m_tableMask;
        }
        if (m_numberOfNodes>=m_resizeThreshold) {
            resizeTable();
            slot=hashCode&m_tableMask;
            while (m_tableNodes[slot]!=0)
                slot=(slot+1)&m_tableMask;
        }
        // the new child comes first in the list of the children of the parent
        int nextSibling=m_nodes[parent*NODE_SIZE+NODE_FIRST_CHILD];
        int child=newNode(parent,nextSibling,object);
        if (nextSibling!=-1)
            m_nodes[nextSibling*NODE_SIZE+NODE_PREVIOUS_SIBLING]=child;
        m_nodes[parent*NODE_SIZE+NODE_FIRST_CHILD]=child;
        m_tableNodes[slot]=child+1;
        m_tableParents[slot]=parent;
        m_numberOfNodes++;
        return child;
    }
    protected int newNode(int parent,int nextSibling,Object object) {
        int node;
        if (m_firstFreeNode!=-1) {
            node=m_firstFreeNode;
            m_firstFreeNode=m_nodes[node*NODE_SIZE+NODE_NEXT_SIBLING];
        }
        else {
            node=m_afterLastNode++;
            if (node==m_objects.length) {
                if (node>=Integer.MAX_VALUE/NODE_SIZE/2)
                    throw new OutOfMemoryError("The space of nodes in TupleIndex was exhausted: the ontology is just too large.");
                m_nodes=Arrays.copyOf(m_nodes,m_nodes.length*2);
                m_objects=Arrays.copyOf(m_objects,m_objects.length*2);
            }
        }
        int start=node*NODE_SIZE;
        m_nodes[start+NODE_PARENT]=parent;
        m_nodes[start+NODE_FIRST_CHILD]=-1;
        m_nodes[start+NODE_PREVIOUS_SIBLING]=-1;
        m_nodes[start+NODE_NEXT_SIBLING]=nextSibling;
        m_objects[node]=object;
        return node;
    }
    protected void removeNode(int node) {
        int start=node*NODE_SIZE;
        int parent=m_nodes[start+NODE_PARENT];
        Object object=m_objects[node];
        int slot=hash(object,parent)&m_tableMask;
        while (m_tableNodes[slot]-1!=node) {
            if (m_tableNodes[slot]==0)
                throw new IllegalStateException("Internal error: should be able to remove the child node.");
            slot=(slot+1)&m_tableMask;
        }
        // fill the slot from the following ones, so that every node stays reachable from its home slot
        int hole=slot;
        int next=(hole+1)&m_tableMask;
        while (m_tableNodes[next]!=0) {
            int home=hash(m_objects[m_tableNodes[next]-1],m_tableParents[next])&m_tableMask;
            if (((next-home)&m_tableMask)>=((next-hole)&m_tableMask)) {
                m_tableNodes[hole]=m_tableNodes[next];
                m_tableParents[hole]=m_tableParents[next];
                hole=next;
            }
            next=(next+1)&m_tableMask;
        }
        m_tableNodes[hole]=0;
        m_numberOfNodes--;
        int previousSibling=m_nodes[start+NODE_PREVIOUS_SIBLING];
        int nextSibling=m_nodes[start+NODE_NEXT_SIBLING];
        if (previousSibling==-1)
            m_nodes[parent*NODE_SIZE+NODE_FIRST_CHILD]=nextSibling;
        else
            m_nodes[previousSibling*NODE_SIZE+NODE_NEXT_SIBLING]=nextSibling;
        if (nextSibling!=-1)
            m_nodes[nextSibling*NODE_SIZE+NODE_PREVIOUS_SIBLING]=previousSibling;
        m_objects[node]=null;
        m_nodes[start+NODE_NEXT_SIBLING]=m_firstFreeNode;
        m_firstFreeNode=node;
    }
    protected void resizeTable() {
        if (m_tableNodes.length==0x40000000) {
            m_resizeThreshold=Integer.MAX_VALUE;
            return;
        }
        int[] oldNodes=m_tableNodes;
        int[] oldParents=m_tableParents;
        int length=oldNodes.length*2;
        m_tableNodes=new int[length];
        m_tableParents=new int[length];
        m_tableMask=length-1;
        m_resizeThreshold=(int)(length*LOAD_FACTOR);
        for (int oldSlot=0;oldSlot<oldNodes.length;oldSlot++) {
            int entry=oldNodes[oldSlot];
            if (entry!=0) {
                int parent=oldParents[oldSlot];
                int slot=hash(m_objects[entry-1],parent)&m_tableMask;
                while (m_tableNodes[slot]!=0)
                    slot=(slot+1)&m_tableMask;
                m_tableNodes[slot]=entry;
                m_tableParents[slot]=parent;
            }
        }
    }

    public static class TupleIndexRetrieval implements Serializable {
        private static final long serialVersionUID=3052986474027614596L;

        protected final TupleIndex m_tupleIndex;
        protected final Object[] m_bindingsBuffer;
        protected final int[] m_selectionIndices;
        protected final int m_selectionIndicesLength;
        protected final int m_indexingSequenceLength;
        protected int m_currentTrieNode;

        public TupleIndexRetrieval(TupleIndex tupleIndex,Object[] bindingsBuffer,int[] selectionIndices) {
            m_tupleIndex=tupleIndex;
            m_bindingsBuffer=bindingsBuffer;
            m_selectionIndices=selectionIndices;
            m_selectionIndicesLength=m_selectionIndices.length;
            m_indexingSequenceLength=tupleIndex.m_indexingSequence.length;
        }
        public void open() {
            TupleIndex tupleIndex=m_tupleIndex;
            m_currentTrieNode=tupleIndex.m_root;
            for (int position=0;position<m_selectionIndicesLength;position++) {
                Object object=m_bindingsBuffer[m_selectionIndices[position]];
                m_currentTrieNode=tupleIndex.getChildNode(m_currentTrieNode,object);
                if (m_currentTrieNode==-1)
                    return;
            }
            int[] nodes=tupleIndex.m_nodes;
            if (m_selectionIndicesLength==0 && nodes[tupleIndex.m_root*NODE_SIZE+NODE_FIRST_CHILD]==-1)
                m_currentTrieNode=-1;
            else {
                for (int index=m_selectionIndicesLength;index<m_indexingSequenceLength;index++)
                    m_currentTrieNode=nodes[m_currentTrieNode*NODE_SIZE+NODE_FIRST_CHILD];
            }
        }
        public boolean afterLast() {
            return m_currentTrieNode==-1;
        }
        public int getCurrentTupleIndex() {
            return m_tupleIndex.m_nodes[m_currentTrieNode*NODE_SIZE+NODE_TUPLE_INDEX];
        }
        public void next() {
            int[] nodes=m_tupleIndex.m_nodes;
            int trieNodeDepth=m_indexingSequenceLength;
            while (trieNodeDepth!=m_selectionIndicesLength && nodes[m_currentTrieNode*NODE_SIZE+NODE_NEXT_SIBLING]==-1) {
                m_currentTrieNode=nodes[m_currentTrieNode*NODE_SIZE+NODE_PARENT];
                trieNodeDepth--;
            }
            if (trieNodeDepth==m_selectionIndicesLength)
                m_currentTrieNode=-1;
            else {
                m_currentTrieNode=nodes[m_currentTrieNode*NODE_SIZE+NODE_NEXT_SIBLING];
                for (int index=trieNodeDepth;index<m_indexingSequenceLength;index++)
                    m_currentTrieNode=nodes[m_currentTrieNode*NODE_SIZE+NODE_FIRST_CHILD];
            }
        }
    }
}
