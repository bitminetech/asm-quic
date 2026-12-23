import Reference.QuicInitialInstall
import Proofs.QuicInitialDeriveReference

namespace Quic.InitialInstall
open Quic.InstallKeys (Direction choose)
open Quic.InitialDerive (keys keysSize)

theorem size (x : Input) : (reference x).keys.length = 96 := by
  simp only [reference, material, List.length_append, keysSize]

theorem client (x : Input) (h : x.role = 0) :
    (reference x).keys = keys x.dcid .server ++ keys x.dcid .client := by
  simp only [reference, material, side, choose, if_pos h]

theorem server (x : Input) (h : x.role ≠ 0) :
    (reference x).keys = Quic.InitialDerive.reference x.dcid := by
  simp only [reference, material, side, choose, if_neg h, Quic.InitialDerive.reference]

theorem installed (x : Input) : (reference x).flags &&& 3 = 3 := by
  change (x.flags ||| 3) &&& 3 = 3
  generalize x.flags = f
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_and, BitVec.getLsbD_or]
  exact Or.inr

end Quic.InitialInstall

#print axioms Quic.InitialInstall.size
#print axioms Quic.InitialInstall.client
#print axioms Quic.InitialInstall.server
#print axioms Quic.InitialInstall.installed
