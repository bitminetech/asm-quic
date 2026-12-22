import Proofs.QuicMessageHashARM64Data
import Proofs.QuicRandomARM64Finish
import Proofs.QuicRandomARM64Setup
namespace Quic.Random.ARM64
open Arm64 Quic.Baseline
open Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)

set_option maxRecDepth 22000
set_option maxHeartbeats 1800000
variable {base delta a p : Address} {s t u : State}



open Quic.MessageHash.ARM64 (extractRead shaKeeps)
open Quic.TPWrite.ARM64.Access (Retained)
variable {obs : List Crypto.ARM64.Imported.InstructionObservation}
variable {z : State} {m l : Memory} {i j off n : Nat}

theorem sameInputs {s' z' t' : State} (h : Entered s z t base delta) (g : Entered s' z' t' base delta)
    (pub : Public s s') : Crypto.ARM64.Imported.SamePublicCall t t' := by
  have sp : buf s = buf s' := congrArg (fun x => x - 208) pub.1
  constructor
  · rw [h.arg,g.arg,sp]
  · rw [h.dst,g.dst,digestPtr,digestPtr,sp]
  · rw [h.sp,g.sp,sp]
  · rw [h.lr,g.lr]
  · rw [h.arg,g.arg]
    exact h.data.packed.headers.2.1.trans g.data.packed.headers.2.1.symm

def HasDigest (s z : State) (m : Memory) :=
  collect m.read8 (digestPtr s) 32 = block (collect s.mem.read8 (key s) 32) (z.mem.read64 (counter s))

theorem hashed (e : Entry base delta s) (prev : Stable s z.mem) (h : Entered s z t base delta)
    (result : ShaReturn t u) : HasDigest s z u.mem := by
  have out := result.2.2.2.2.1
  rw [h.arg,h.dst,h.data.packed.headers.2.2] at out
  unfold HasDigest
  rw [← prev.keyBytes e]
  refine Eq.trans ?_ (h.data.packed.digest (extractRead _) (extractRead _))
  apply List.ext_getElem
  · simp [collect]
  intro i hi hj
  have bound : i < 32 := by simpa [collect] using hi
  have same := out i bound
  rw [getElem!_pos _ _ (by simpa [digest] using bound)] at same
  simpa [collect,offset,digest,bytes] using same

theorem Advanced.keep (h : Advanced s z m) (e : Entry base delta s) (rights : Retained m l)
    (same : ∀ p, protectedAt s p → l.cells p = m.cells p) : Advanced s z l := by
  refine ⟨⟨h.stable.keep.trans rights,?_⟩,?_,?_⟩
  · intro p hp hc hd
    rw [same p hp,h.stable.frame p hp hc hd]
  · intro p hp
    have sep := e.dstFree p (by unfold away at hp;unfold Native.inside;omega)
    rw [same p (.inl sep),h.same p hp]
  · refine Eq.trans ?_ h.count
    apply read64_agrees
    intro i hi
    have bound := e.keyEnd
    have ctr := counterNat e
    exact same _ (.inl (e.keyFree (offset (counter s) i)
      (by unfold Native.inside;rw [offsetNat _ _ (by omega)];omega)).1)

structure Hashed (base : Address) (s z t : State) : Prop where
  pc : t.pc = base+112
  live : t.status = .Running
  sp : t.sp = buf s
  keyEq : key t = key s
  cursor : reg t 20 = reg z 20
  remaining : reg t 21 = reg z 21
  data : Advanced s z t.mem
  hash : HasDigest s z t.mem

theorem resumed (e : Entry base delta s) (prev : Stable s z.mem) (h : Entered s z t base delta)
    (run : HashRun (shaPC base delta) t obs u) : Hashed base s z u := by
  obtain ⟨_,exec,_,_,result⟩ := run
  have frame := result.2.2.2.2.2.2.2.1
  rw [h.sp,h.dst,bufNat e,digestNat e] at frame
  have lo := e.room
  have saved := result.2.2.2.2.2.1
  refine ⟨result.1.trans h.lr,result.2.2.1,result.2.1.trans h.sp,?_,
    (saved 1).trans h.cursor,(saved 2).trans h.remaining,
    h.data.toAdvanced.keep e (shaKeeps exec) ?_,hashed e prev h result⟩
  · exact (congrArg (· + 224) (saved 8)).trans h.keyEq
  · intro p hp
    unfold protectedAt free at hp
    apply frame <;> omega

#print axioms resumed
end Quic.Random.ARM64
