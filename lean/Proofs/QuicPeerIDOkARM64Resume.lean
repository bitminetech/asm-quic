import Proofs.QuicPeerIDOkARM64Enter
namespace Quic.PeerIDOk.ARM64
open Arm64 Quic.Baseline
open Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)

set_option maxRecDepth 22000
set_option maxHeartbeats 1800000
variable {base delta a p : Address} {s t u : State}


open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)
open Quic.MessageHash.ARM64 (writable)
variable {i j k n : Nat} {m l : Memory} {q : Bool} {v : State} {x : Address}

open Quic.MessageHash.ARM64 (shaKeeps)
variable {obs : List Crypto.ARM64.Imported.InstructionObservation}

theorem sameInputs {s' t' : State} (h : Entered s t base delta) (g : Entered s' t' base delta)
    (pub : Public s s') : Crypto.ARM64.Imported.SamePublicCall t t' := by
  have sp : buf s = buf s' := congrArg (fun x => x - 352) pub.1
  constructor
  · rw [h.arg,g.arg,sp]
  · rw [h.dst,g.dst,digestPtr,digestPtr,sp]
  · rw [h.sp,g.sp,sp]
  · rw [h.lr,g.lr]
  · rw [h.arg,g.arg]
    exact h.headers.2.1.trans g.headers.2.1.symm

theorem hashed (h : Entered s t base delta) (result : ShaReturn t u) :
    collect u.mem.read8 (digestPtr s) 32 =
      (EthLib.Cryptography.Hash.Sha256.hash32 (collect s.mem.read8 (host s) (size s)).toByteArray).toList := by
  have out := result.2.2.2.2.1
  rw [h.arg,h.dst,h.headers.2.2,show (BitVec.ofNat 64 (size s)).toNat = size s from
    Nat.mod_eq_of_lt (BitVec.isLt _)] at out
  rw [← h.data]
  apply List.ext_getElem
  · simp [collect]
  intro i hi hj
  have bound : i < 32 := by simpa [collect] using hi
  have same := out i bound
  rw [getElem!_pos _ _ (by simpa [digest] using bound)] at same
  simpa [collect,offset,digest,bytes] using same

theorem resumed (e : Entry base delta s) (h : Entered s t base delta)
    (run : HashRun (size s) (shaPC base delta) t obs u) (long : ¬ size s ≤ 42) :
    ∃ v, Path base delta u [⟨base+320,4,[]⟩] v ∧ Prepared base s v := by
  obtain ⟨_,exec,_,_,result⟩ := run
  have frame := result.2.2.2.2.2.2.2.1
  rw [h.sp,h.dst,bufNat e,digestNat e] at frame
  have lo := e.room
  have stable : Stable s u.mem := by
    refine ⟨h.stable.keep.trans (shaKeeps exec),?_⟩
    intro p hp
    refine Eq.trans ?_ (h.stable.frame p hp)
    unfold protectedAt free at hp
    apply frame <;> omega
  have tag (i : Nat) (hi : i < 160) : u.mem.read8 (loc s i) = t.mem.read8 (loc s i) := by
    have val := locNat e (i:=i) (by omega)
    simp only [Memory.read8,frame _ (by omega : (loc s i).toNat < s.sp.toNat-192 ∨
      s.sp.toNat-192+32 ≤ (loc s i).toNat) (by omega)]
  have pc : u.pc = offset base (4*80) := result.1.trans h.lr
  have p := one (s:=u) (k:=80) (stable.code e) (by decide) pc result.2.2.1 (dec80 e) (op80_eq _ _)
  refine ⟨_,p,?_,result.2.2.1,result.2.1.trans h.sp,(result.2.2.2.2.2.1 1).trans h.bp,?_,stable,?_⟩
  · change u.pc+4 = _
    rw [pc,offset,BitVec.add_assoc];rfl
  · rw [idSize,if_neg long];rfl
  · change agrees s u.mem
    have first : u.mem.read8 (idPtr s) = 18 := (tag 158 (by decide)).trans h.tag.1
    have second := (tag 159 (by decide)).trans h.tag.2
    have length : (collect s.mem.read8 (host s) (size s)).length = size s := by simp [collect]
    rw [agrees,idSize,if_neg long,show 34 = 32+2 from rfl,prefixed,peerID,length,if_neg long,
      first,idNext,second,idBody,show loc s 160 = digestPtr s from rfl,hashed h result]
    rfl

#print axioms resumed
end Quic.PeerIDOk.ARM64
