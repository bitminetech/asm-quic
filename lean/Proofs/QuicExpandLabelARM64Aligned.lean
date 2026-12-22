import Proofs.QuicExpandLabelARM64Check

namespace Quic.ExpandLabel.ARM64
open Quic.HkdfExtract
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

open Quic.MessageHash.ARM64 (writable)
variable {n ret : Nat} {src dst : Address} {l : Memory}

variable {pc : Nat} {start : State}

def callState (base : Address) (pc : Nat) (s : State) :=
  {s with pc := copyPC base, regs := s.regs.write 30 (atByte base (4*(pc+8)))}

theorem callSite (e : Entry os base s) (site : pc = 42 ∨ pc = 67 ∨ pc = 112)
    (h : At base s t (4*(pc+7))) :
    Path (win os) base t [plain base (pc+7)] (callState base pc t) := by
  rcases site with rfl|rfl|rfl
  · have p := one (s:=t) (k:=49) (h.fixed.code e) (by decide) h.pc h.live
      (dec49 (win os)) (op49_eq _ _)
    have eq : op49 t = callState base 42 t := by
      unfold op49 callState
      rw [h.pc,copyPC,atByte,BitVec.add_assoc,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl
    rw [eq] at p
    exact p
  · have p := one (s:=t) (k:=74) (h.fixed.code e) (by decide) h.pc h.live
      (dec74 (win os)) (op74_eq _ _)
    have eq : op74 t = callState base 67 t := by
      unfold op74 callState
      rw [h.pc,copyPC,atByte,BitVec.add_assoc,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl
    rw [eq] at p
    exact p
  · have p := one (s:=t) (k:=119) (h.fixed.code e) (by decide) h.pc h.live
      (dec119 (win os)) (op119_eq _ _)
    have eq : op119 t = callState base 112 t := by
      unfold op119 callState
      rw [h.pc,copyPC,atByte,BitVec.add_assoc,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl
    rw [eq] at p
    exact p

def alignedLog (base : Address) (s : State) (src dst : Address) (pc n : Nat) : List Segment :=
  [.body [plain base (pc+6),plain base (pc+7)],
    .copy (copyLog base s src dst n),
    .body [⟨atByte base (4*(pc+8)),4,[(.read,work s+568,8)]⟩,plain base (pc+9)]]

theorem alignedPath (e : Entry os base s) (site : pc = 42 ∨ pc = 67 ∨ pc = 112)
    (g : Transfer s src dst n)
    (off : ∀ p, within dst n p → ¬ within (spot s 1392) 16 p)
    (arm : Armed base s t src dst n (pc+6)) :
    ∃ u, Outer (win os) base t (alignedLog base s src dst pc n) u ∧
      At base s u (4*(pc+22)) ∧ reg u 0 = atByte dst n ∧ Copied t u src dst n := by
  have h := arm.atSite
  have p := one (s:=t) (k:=pc+6) (h.fixed.code e) (by omega) h.pc h.live (at48 (win os) site) (op48_eq _ _)
  let v := op48 t
  have next : At base s v (4*(pc+7)) := ⟨stepPC h.pc,h.live,h.sp,h.fixed⟩
  have q := callSite e site next
  let callee := callState base pc v
  have ptr : reg callee 2 = spot s 1392 := by
    change t.sp+560 = _
    rw [h.sp];exact workAdd s 560
  obtain ⟨w,run,r,d⟩ := copyLeaf (t:=callee) (ret:=4*(pc+8)) e g rfl h.live h.sp h.fixed rfl
    ptr arm.source arm.dest arm.amount
  have addr : w.sp+568 = spot s 1400 := by rw [r.sp];exact workAdd s 568
  have read : w.mem.canRead (w.sp+568) 8 = true := by
    rw [addr]
    exact r.fixed.keep.readable _ _ (e.stackRead 1400 8 (by decide))
  have data : w.mem.read64 (w.sp+568) = atByte dst n := by
    rw [addr,← arm.last]
    apply read64_agrees
    intro i hi
    apply d.cells
    intro hit
    apply off _ hit
    change within (spot s 1392) 16 (atByte (spot s 1400) i)
    rw [plus,within,e.stack.index (by decide),e.stack.index (by omega)]
    omega
  have p8 := one (s:=w) (k:=pc+8) (r.fixed.code e) (by omega) r.pc r.live (at50 (win os) site)
    (op50_eq _ _ (workAlign e r.sp) read)
  let y := op50 w
  have pc9 : y.pc = atByte base (4*(pc+9)) := stepPC r.pc
  have p9 := one (s:=y) (k:=pc+9) (r.fixed.code e) (by omega) pc9 r.live (at51 (win os) site) (op51_eq _ _)
  have head : Path (win os) base t [plain base (pc+6),plain base (pc+7)] callee := by
    rcases site with rfl|rfl|rfl <;> exact p.trans q
  have tail : Path (win os) base w
      [⟨atByte base (4*(pc+8)),4,[(.read,work s+568,8)]⟩,plain base (pc+9)] (op51 y) := by
    rw [← r.sp]
    rcases site with rfl|rfl|rfl <;> exact p8.trans p9
  refine ⟨op51 y,.cons (.body head) (.cons (.copy run) (.cons (.body tail) (.done _))),
    ⟨?_,r.live,r.sp,r.fixed⟩,data,
    ⟨d.saved.r19,d.saved.r20,d.saved.r21,d.saved.r22,d.saved.r23,d.saved.r24,d.saved.r25,d.saved.r26⟩,
    d.keep,d.cells,d.data⟩
  change y.pc+52 = _
  rw [pc9,show 4*(pc+22) = 4*(pc+9)+52 by omega,← plus];rfl

end Quic.ExpandLabel.ARM64
