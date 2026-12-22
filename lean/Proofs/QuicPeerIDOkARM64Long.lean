import Proofs.QuicPeerIDOkARM64Stage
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

theorem stageLong (e : Entry base delta s) (h : Chosen base s t) (long : ¬ size s ≤ 42) :
    ∃ u, Path base delta t (stageLog base s false) u ∧ Ready base s u false := by
  have pc40 := h.pc
  rw [if_neg long] at pc40
  have sp40 := h.sp
  have s40 := h.stable
  have p40 := one (s:=t) (k:=40) (s40.code e) (by decide) pc40 h.live (dec40 e)
    (op40_eq _ _ (bufAlign e sp40) (by rw [sp40];exact s40.grant e (i:=16) (k:=8) (by decide)))
  let z41 := op40 t
  have pc41 : z41.pc = offset base (4*41) := stepPC (v:=t) (i:=40) pc40 rfl
  have m41 : z41.mem = t.mem.write64 (loc s 16) (BitVec.ofNat 64 (size s)) := by
    change t.mem.write64 (t.sp+16) (reg t 21) = _
    rw [sp40,h.length];rfl
  have s41 : Stable s z41.mem := by
    rw [m41];exact s40.word e (by unfold Writable;decide) _
  have p41 := one (s:=z41) (k:=41) (s41.code e) (by decide) pc41 h.live (dec41 e)
    (op41_eq _ _)
  let z42 := op41 z41
  have pc42 : z42.pc = offset base (4*42) := stepPC (v:=z41) (i:=41) pc41 rfl
  have p42 := one (s:=z42) (k:=42) (s41.code e) (by decide) pc42 h.live (dec42 e)
    (op42_eq _ _)
  let z43 := op42 z42
  have pc43 : z43.pc = offset base (4*43) := stepPC (v:=z42) (i:=42) pc42 rfl
  have p43 := one (s:=z43) (k:=43) (s41.code e) (by decide) pc43 h.live (dec43 e)
    (op43_eq _ _)
  let z44 := op43 z43
  have pc44 : z44.pc = offset base (4*44) := stepPC (v:=z43) (i:=43) pc43 rfl
  have p44 := one (s:=z44) (k:=44) (s41.code e) (by decide) pc44 h.live (dec44 e)
    (op44_eq _ _)
  let z45 := op44 z44
  have pc45 : z45.pc = offset base (4*45) := stepPC (v:=z44) (i:=44) pc44 rfl
  have sp45 : z45.sp = buf s := h.sp
  have p45 := one (s:=z45) (k:=45) (s41.code e) (by decide) pc45 h.live (dec45 e)
    (op45_eq _ _ (bufAlign e sp45) (by rw [sp45];simpa only [loc0] using s41.grant e (i:=0) (k:=8) (by decide)))
  let z46 := op45 z45
  have pc46 : z46.pc = offset base (4*46) := stepPC (v:=z45) (i:=45) pc45 rfl
  have m46 : z46.mem = z45.mem.write64 (loc s 0) (152) := by
    change z45.mem.write64 (z45.sp) (reg z45 17) = _
    rw [sp45,show reg z45 17 = 152 by simp [z45,z44,z43,z42,op44,op43,op42,op41,reg,Quic.HeapFree.ARM64.reg,State.readReg64,RegFile.read,RegFile.write],loc0]
  have s46 : Stable s z46.mem := by
    rw [m46];exact s41.word e (by unfold Writable;decide) _
  have p46 := one (s:=z46) (k:=46) (s46.code e) (by decide) pc46 h.live (dec46 e)
    (op46_eq _ _)
  let z47 := op46 z46
  have pc47 : z47.pc = offset base (4*47) := stepPC (v:=z46) (i:=46) pc46 rfl
  have sp47 : z47.sp = buf s := h.sp
  have p47 := one (s:=z47) (k:=47) (s46.code e) (by decide) pc47 h.live (dec47 e)
    (op47_eq _ _ (bufAlign e sp47) (by rw [sp47];exact s46.grant e (i:=8) (k:=8) (by decide)))
  let z48 := op47 z47
  have pc48 : z48.pc = offset base (4*48) := stepPC (v:=z47) (i:=47) pc47 rfl
  have m48 : z48.mem = z47.mem.write64 (loc s 8) (24) := by
    change z47.mem.write64 (z47.sp+8) (reg z47 17) = _
    rw [sp47,show reg z47 17 = 24 from rfl];rfl
  have s48 : Stable s z48.mem := by
    rw [m48];exact s46.word e (by unfold Writable;decide) _
  have log := p40.trans (p41.trans (p42.trans (p43.trans (p44.trans (p45.trans (p46.trans (p47)))))))
  simp only [observe,sp40,sp45,sp47] at log
  refine ⟨z48,log,pc48,h.live,h.sp,h.bp,h.length,(decide_eq_false long).symm,s48,?_⟩
  have m : z48.mem = ((t.mem.write64 (loc s 16) (BitVec.ofNat 64 (size s))).write64
      (loc s 0) 152).write64 (loc s 8) 24 := by
    rw [m48,show z47.mem = z46.mem from rfl,m46,show z45.mem = z41.mem from rfl,m41]
  rw [m]
  refine ⟨?_,word_roundtrip _ _ _,?_⟩
  · rw [otherWord e (by decide) (by decide) (by decide),word_roundtrip]
  · rw [otherWord e (by decide) (by decide) (by decide),otherWord e (by decide) (by decide) (by decide),word_roundtrip]

theorem stage (e : Entry base delta s) (h : Chosen base s t) (mode : q = decide (size s ≤ 42)) :
    ∃ u, Path base delta t (stageLog base s q) u ∧ Ready base s u q := by
  cases q
  · exact stageLong e h (of_decide_eq_false mode.symm)
  · exact stageShort e h (of_decide_eq_true mode.symm)

end Quic.PeerIDOk.ARM64
