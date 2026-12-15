import Expected.QuicHistoryReserveARM64
import Proofs.QuicHistoryReserveARM64Access
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveARM64Recover

namespace Quic.HistoryReserve.ARM64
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

def exitEvents (k : Public) :=
  [cpu k 96 (some (.read,(Offset (fp k.b) 80),16)),
       cpu k 97 (some (.read,(Offset (fp k.b) 64),16)),
       cpu k 98 (some (.read,(Offset (fp k.b) 48),16)),
       cpu k 99 (some (.read,(Offset (fp k.b) 32),16)),
       cpu k 100 (some (.read,(Offset (fp k.b) 16),16)),
       cpu k 101 (some (.read,(fp k.b),16)),
       cpu k 102 none]

def unwind (c : Call os) (s : State) :=
  ((set (set s 29 (reg c.s 29)) 30 (reg c.s 30)).writeReg64 .sp c.s.sp).advancePC

theorem lastPair {data : Bytes} (h : At c data 101 s) :
    Route c s [cpu c.d.key 101 (some (.read,fp c.d.b,16))] (unwind c s) := by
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
  refine tick (i := 101) (op := .ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 128))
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

theorem returnPair {data : Bytes} (h : At c data 101 s) :
    Route c s [cpu c.d.key 101 (some (.read,fp c.d.b,16)),cpu c.d.key 102 none]
      ((unwind c s).setPC c.d.b.ret) := by
  have pc : (unwind c s).pc = address c.d.b.entry 102 := by
    change s.pc+4 = _;rw [h.2,nextAddress]
  refine (lastPair h).cons (tick (i := 102) (op := .ret .lr)
    (by decide) pc h.1.live h.1.permission.caller (by decide +kernel) ?_ trivial ?_)
  · change Event.caller (unwind c s).pc none = _
    rw [pc];rfl
  · change (unwind c s).setPC (reg c.s 30) = _
    rw [c.link]

theorem exitBlock {data : Bytes} {status : Nat} (h : At c data 96 s)
    (value : reg s 0 = BitVec.ofNat 64 status) :
    ∃ t, Invariant c (.returned status) data t ∧ Route c s (exitEvents c.d.key) t := by
  obtain ⟨p1,h1⟩ := restoreAt 27 28 10 h (by decide) (by decide) (by decide +kernel) rfl
  obtain ⟨p2,h2⟩ := restoreAt 25 26 8 h1 (by decide) (by decide) (by decide +kernel) rfl
  obtain ⟨p3,h3⟩ := restoreAt 23 24 6 h2 (by decide) (by decide) (by decide +kernel) rfl
  obtain ⟨p4,h4⟩ := restoreAt 21 22 4 h3 (by decide) (by decide) (by decide +kernel) rfl
  obtain ⟨p5,h5⟩ := restoreAt 19 20 2 h4 (by decide) (by decide) (by decide +kernel) rfl
  have route := p1.cons (p2.cons (p3.cons (p4.cons (p5.cons (returnPair h5)))))
  refine ⟨_,?_,route⟩
  refine ⟨⟨h.1.live,rfl,rfl,h.1.vectors,?_⟩,h.1.frame,value,h.1.view.state⟩
  intro i bound
  have options : i = 18#5 ∨ i = 19#5 ∨ i = 20#5 ∨ i = 21#5 ∨ i = 22#5 ∨ i = 23#5 ∨ i = 24#5 ∨ i = 25#5 ∨ i = 26#5 ∨ i = 27#5 ∨ i = 28#5 ∨ i = 29#5 ∨ i = 30#5 ∨ i = 31#5 := by bv_omega
  rcases options with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h.1.platform.1
  all_goals first | rfl | exact h.1.platform.2

end Quic.HistoryReserve.ARM64
