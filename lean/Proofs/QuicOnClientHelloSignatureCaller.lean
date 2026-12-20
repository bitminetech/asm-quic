import Proofs.QuicOnClientHelloSignature
import Expected.QuicOnClientHelloRegions

namespace Quic.OnClientHello.Registered
open Quic.Baseline
open Quic.Put24.Contract (Load Profile)
open Quic.TPRead.Registered (readsImage)
open Quic.HeapAlloc.Registered (inside_offset)
open Quic.StreamFree.Registered (subvalid)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

def signatureCall : Profile → Nat
  | .linuxRV => 1210
  | .linuxArm | .windowsArm | .macosArm => 1740
  | _ => 2173

def signatureWindow (p : Profile) : List UInt8 :=
  let pair := SigalgsOk.incoming p .clientHello
  pair.1 ++ pair.2

theorem signatureBytes (p : Profile) :
    ((fetchImage p).drop (signatureCall p)).take (signatureWindow p).length =
      signatureWindow p := by
  cases p <;> decide +kernel

theorem signatureCaller {p : Profile} {b : Buffers} {calls : Calls p} {l : Load p}
    {read : Address → BitVec 8} (g : Geometry p b) (loc : Located l calls b)
    (link : Resolved l calls) (entry : l.linkedEntry = (linkMap p).entry)
    (image : readsImage read b.entry (fetchImage p)) :
    SigalgsOk.LoadedCaller (calls (signatureSite p)) read := by
  have call := (signatureAddresses loc link entry).2
  have resume : signatureResume p = signatureCall p + p.callLength := by cases p <;> rfl
  rw [SigalgsOk.callReturn,plus,resume,BitVec.ofNat_add,← BitVec.add_assoc] at call
  have addr : (calls (signatureSite p)).actualCall = b.entry + BitVec.ofNat 64 (signatureCall p) :=
    by bv_omega
  obtain ⟨_,⟨c,h⟩⟩ := signatureIdentity link
  cases c
  refine ⟨.clientHello,h,?_⟩
  change (Region.mk _ (signatureWindow p).length).Valid ∧
    readsImage read (calls (signatureSite p)).actualCall (signatureWindow p)
  rw [addr]
  have bound : signatureCall p + (signatureWindow p).length ≤ (fetchImage p).length := by
    cases p <;> decide +kernel
  refine ⟨subvalid g.code (inside_offset g.code bound (by cases p <;> decide)),?_⟩
  intro i hi
  rw [BitVec.add_assoc,← BitVec.ofNat_add,image _ (by omega)]
  have hit := congrArg (fun w : List UInt8 => w[i]?) (signatureBytes p)
  simp only [List.getElem?_take,List.getElem?_drop,hi,if_true] at hit
  rw [List.getElem?_eq_getElem (by omega),List.getElem?_eq_getElem hi] at hit
  rw [Option.some.inj hit]

end Quic.OnClientHello.Registered
