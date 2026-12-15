import Proofs.QuicStreamLostARM64Prologue
namespace Quic.StreamLoss.ARM64
open Arm64 Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapAlloc.Registered (inside)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t u : State}

def recover (c : Call os) (s : State) (r q : BitVec 5) (j : Nat) :=
  (set (set s r (savedValue c.s j)) q (savedValue c.s (j+1))).advancePC

theorem restoreAt {n : Nat} {data : Bytes} (r q : BitVec 5) (j : Nat) (h : At c data n s)
    (hn : n < words.length) (hj : j+1 < 12)
    (dec : instruction n = .ldp .W64 false (.gpr r) (.gpr q) (.Offset .sp (BitVec.ofNat 64 (8*j))))
    (keep : reg (recover c s r q j) 18 = reg s 18)
    (raw : (recover c s r q j).regs.read 31 = s.regs.read 31 := by rfl) :
    Route c s [cpu c.d.key n (some (.read,Offset (fp c.d.b) (8*j),16))] (recover c s r q j) ∧
      At c data (n+1) (recover c s r q j) := by
  have next : s.sp + BitVec.ofNat 64 (8*j) + 8 = s.sp + BitVec.ofNat 64 (8*(j+1)) := by
    simp only [Nat.mul_add,Nat.mul_one,BitVec.ofNat_add,BitVec.add_assoc];rfl
  have lo := h.1.permission.stackRead _ _ (onStack c (i := 8*j) (w := 8) (by omega) (by decide))
  have hi := h.1.permission.stackRead _ _ (onStack c (i := 8*(j+1)) (w := 8) (by omega) (by decide))
  rw [← h.1.sp] at lo hi
  refine ⟨tick hn h.2 h.1.live h.1.permission.caller dec ?_
    (.inr (.inr (onStack c (by omega) (by decide)))) ?_,
    ⟨h.1.view,h.1.permission,h.1.frame,h.1.live,h.1.sp,h.1.vectors,⟨keep.trans h.1.platform.1,raw.trans h.1.platform.2⟩⟩,?_⟩
  · change Event.caller s.pc (some (.read,s.sp + BitVec.ofNat 64 (8*j),16)) = _
    rw [h.2,h.1.sp];rfl
  · change (if !s.spAligned then _ else _) = _
    rw [spOK h.1]
    simp only [Bool.not_true,Bool.false_eq_true,if_false]
    change (if !(s.mem.canRead (s.sp + BitVec.ofNat 64 (8*j)) 8 &&
      s.mem.canRead (s.sp + BitVec.ofNat 64 (8*j) + 8) 8) then _ else
      (set (set s r (s.mem.read64 (s.sp + BitVec.ofNat 64 (8*j)))) q
        (s.mem.read64 (s.sp + BitVec.ofNat 64 (8*j) + 8))).advancePC) = _
    unfold Offset at lo hi
    rw [next,lo,hi,reloaded h.1 (j := j) (by omega),reloaded h.1 hj]
    rfl
  · change s.pc+4 = _;rw [h.2,nextAddress]

def unwind (c : Call os) (s : State) :=
  ((set (set s 29 (reg c.s 29)) 30 (reg c.s 30)).writeReg64 .sp c.s.sp).advancePC

theorem lastPair {data : Bytes} (h : At c data 34 s) :
    Route c s [cpu c.d.key 34 (some (.read,fp c.d.b,16))] (unwind c s) := by
  have back : s.sp + 128 = c.s.sp := by rw [h.1.sp,c.sp];unfold fp;bv_omega
  have lo : s.mem.canRead s.sp 8 = true := by
    rw [h.1.sp]
    exact h.1.permission.stackRead _ _ (by simpa [Offset] using onStack c (i := 0) (w := 8) (by decide) (by decide))
  have hi : s.mem.canRead (s.sp+8) 8 = true := by
    rw [h.1.sp];exact h.1.permission.stackRead _ _ (onStack c (i := 8) (by decide) (by decide))
  have v : s.mem.read64 s.sp = reg c.s 29 := by
    have a := reloaded h.1 (j := 0) (by decide)
    change s.mem.read64 (s.sp + 0#64) = _ at a
    rw [BitVec.add_zero] at a
    exact a
  have w : s.mem.read64 (s.sp+8) = reg c.s 30 := reloaded h.1 (j := 1) (by decide)
  refine tick (i := 34) (op := .ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 128))
    (by decide) h.2 h.1.live h.1.permission.caller (by decide +kernel) ?_ ?_ ?_
  · change Event.caller s.pc (some (.read,s.sp,16)) = _
    rw [h.2,h.1.sp];rfl
  · exact .inr (.inr (by simpa [Offset] using onStack c (i := 0) (w := 16) (by decide) (by decide)))
  · have step : (program c.d.b.entry).evalInst (.ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 128)) s =
        ((set (set s 29 (s.mem.read64 s.sp)) 30 (s.mem.read64 (s.sp + 8))).writeReg64 .sp
          (s.sp + 128)).advancePC := by
      change (if !s.spAligned then _ else _) = _
      rw [spOK h.1]
      simp only [Bool.not_true,Bool.false_eq_true,if_false]
      change (if !(s.mem.canRead s.sp 8 && s.mem.canRead (s.sp+8) 8) then _ else _) = _
      rw [lo,hi];rfl
    rw [step,back,v,w];rfl

theorem returnPair {data : Bytes} (h : At c data 34 s) :
    Route c s [cpu c.d.key 34 (some (.read,fp c.d.b,16)),cpu c.d.key 35 none]
      ((unwind c s).setPC c.d.b.ret) := by
  have pc : (unwind c s).pc = address c.d.b.entry 35 := by
    change s.pc+4 = _;rw [h.2,nextAddress]
  refine (lastPair h).cons (tick (i := 35) (op := .ret .lr)
    (by decide) pc h.1.live h.1.permission.caller (by decide +kernel) ?_ trivial ?_)
  · change Event.caller (unwind c s).pc none = _
    rw [pc];rfl
  · change (unwind c s).setPC (reg c.s 30) = _
    rw [c.link]

theorem exitBlock {data : Bytes} {status : Nat} (h : At c data 29 s)
    (value : reg s 0 = BitVec.ofNat 64 status) :
    ∃ t, (ABI c t ∧ Frame c t ∧ reg t 0 = BitVec.ofNat 64 status ∧
      View c data 12 t) ∧ Route c s (exitEvents c.d.key) t := by
  obtain ⟨p1,h1⟩ := restoreAt 27 28 10 h (by decide) (by decide) (by decide +kernel) rfl
  obtain ⟨p2,h2⟩ := restoreAt 25 26 8 h1 (by decide) (by decide) (by decide +kernel) rfl
  obtain ⟨p3,h3⟩ := restoreAt 23 24 6 h2 (by decide) (by decide) (by decide +kernel) rfl
  obtain ⟨p4,h4⟩ := restoreAt 21 22 4 h3 (by decide) (by decide) (by decide +kernel) rfl
  obtain ⟨p5,h5⟩ := restoreAt 19 20 2 h4 (by decide) (by decide) (by decide +kernel) rfl
  have route := p1.cons (p2.cons (p3.cons (p4.cons (p5.cons (returnPair h5)))))
  refine ⟨_,?_,route⟩
  refine ⟨⟨h.1.live,rfl,rfl,h.1.vectors,?_⟩,h.1.frame,value,h.1.view⟩
  intro i bound
  have options : i = 18#5 ∨ i = 19#5 ∨ i = 20#5 ∨ i = 21#5 ∨ i = 22#5 ∨ i = 23#5 ∨ i = 24#5 ∨ i = 25#5 ∨ i = 26#5 ∨ i = 27#5 ∨ i = 28#5 ∨ i = 29#5 ∨ i = 30#5 ∨ i = 31#5 := by bv_omega
  rcases options with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h.1.platform.1
  all_goals first | rfl | exact h.1.platform.2

end Quic.StreamLoss.ARM64
