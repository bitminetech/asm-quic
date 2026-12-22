import Proofs.QuicSendVNARM64Return
namespace Quic.SendVN.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

open Quic.Action.Registered (Completed rollbackBytes)
open Quic.Action (append_eq_none append_eq_some)

def declinedLog (base : Address) (s : State) : List Event :=
  ⟨base+84,4,[]⟩ :: restoreLog base (stack s)

theorem fitIff (s : State) (base : Address) :
    Fits (inputs s.mem.read8 s.mem.read64 (pointers s)) ↔ (keyAt base s).fits := by
  unfold Fits
  rw [size_eq]
  rfl

theorem read64_eq {n : Memory} (h : ∀ i < 8,
    n.read8 (a + BitVec.ofNat 64 i) = m.read8 (a + BitVec.ofNat 64 i)) :
    n.read64 a = m.read64 a := by
  unfold Memory.read64
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide),
    h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide)]

theorem rejected (e : Entry os base s) (h : Prepared base s t) (r : Returned base s u)
    (done : Completed (keyAt base s) 1 t.mem.read8 u.mem.read8)
    (short : ¬ (keyAt base s).fits) :
    ∃ v, Path base u (declinedLog base s) v ∧ Exit s v := by
  have failed : (keyAt base s).commit 1 = none := append_eq_none (Nat.lt_of_not_ge short)
  have status : reg u 0 = 1 := by rw [r.status,failed];rfl
  have p := one (s:=u) (k:=21) (r.stable.code e) (by decide) r.pc r.live dec21 (op21_eq _ _)
  have back : Written base s (op21 u) := by
    unfold op21
    rw [status,if_pos (by decide)]
    refine ⟨?_,r.live,r.sp,r.stable⟩
    change u.pc+388 = _
    rw [r.pc,BitVec.add_assoc];rfl
  obtain ⟨v,path,mem,sp,ret,live,_,nv⟩ := restorePath e back
  refine ⟨v,p.trans path,sp,ret,live,nv,?_⟩
  have m : (op21 u).mem = u.mem := by rw [op21,status,if_pos (by decide)]
  rw [m] at mem
  have frame (a : Address) (ha : stackFree s a) : v.mem.read8 a = s.mem.read8 a := by
    have eq := rollbackBytes (contract e) done short
    change v.mem.read8 a = _
    rw [mem]
    change u.mem.read8 a = _
    rw [eq]
    simp only [Memory.read8,h.localMem.unchanged a ha]
  apply no_space (mt (fitIff s base).mp short) _ _ frame
  · apply read64_eq
    intro j hj
    exact frame _ (e.geometry.node.word 256 (by decide) j hj).1
  · apply read64_eq
    intro j hj
    exact frame _ (e.geometry.queue.word 16 (by have := e.geometry.used;omega) j hj).1

#print axioms rejected
end Quic.SendVN.ARM64
