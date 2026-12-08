/* Copyright 2026 by eccenca GmbH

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

/**
 * Thrown by a test whose model has grown past the limit set with Tableau.setLargeModelLimit: most of its tree nodes
 * are in subtrees of nodes that were blocked only after they were expanded. The reasoner then repeats the
 * computation with individual reuse, which builds no such subtrees.
 */
public class LargeModelException extends RuntimeException {
    private static final long serialVersionUID=-1306391856278741592L;

    /**
     * @param message message
     */
    public LargeModelException(String message) {
        super(message);
    }
}
