import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Algebra.Group.Hom.Defs

namespace ConstructionUse

def fixedMap {X : Type*} [TopologicalSpace X] (x : X) : ContinuousMap X X :=
  ⟨fun _ => x, continuous_const⟩

theorem fixedContinuous {X : Type*} [TopologicalSpace X] (x : X) :
    Continuous (fixedMap x).toFun :=
  (fixedMap x).continuous_toFun

def unitMap (M : Type*) [One M] : OneHom M M :=
  ⟨fun _ => 1, rfl⟩

def identityMap (M : Type*) [One M] : OneHom M M :=
  ⟨fun x => x, rfl⟩

theorem unitPreserved (M : Type*) [One M] :
    (unitMap M).toFun 1 = 1 :=
  (unitMap M).map_one'

theorem bothPreserve (M : Type*) [One M] :
    (unitMap M).toFun 1 = 1 ∧ (identityMap M).toFun 1 = 1 :=
  ⟨(unitMap M).map_one', (identityMap M).map_one'⟩

end ConstructionUse
