import Proofs.QuicOnLossTimerRISCV64PeriodSend
import Proofs.QuicOnLossTimerRISCV64Compare
import Proofs.QuicOnLossTimerWords

noncomputable section
namespace Quic.OnLossTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

open Quic.SetLossTimer (Space spaceBase unset)
variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}

variable {x : Address}

structure ReturnedPeriod (a : Invocation) (w : Address) (s t : RAMMachine) : Prop where
  ready : Ready a t 192
  keeps : Across s t
  value : HasWord t 10 (w)

def periodOKLog (p : Buffers) : List Event :=
  [⟨p.entry + 184, 4, []⟩,
   ⟨p.entry + 186, 2, [(.read, frameBase p + 120,8)]⟩,
   ⟨p.entry + 188, 4, []⟩]

theorem periodOKScope (e : Loaded load a) :
    Scoped .linuxRV a.b (periodOKLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 390 := rfl
  refine Scoped.cons (g.observed (d := 184) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 186) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read, frameBase a.b + 120,8) from .inr (.inr (Geometry.inStack (frameStore e 120 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 188) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem periodOK {u : RAMMachine} {w : Address} (e : Loaded load a)
    (h : PeriodBack a x u s) (res : periodResult a x = (0,some w)) :
    ∃ t, Runs a (periodOKLog a.b) s t ∧ ReturnedPeriod a w u t := by
  have c := h.ready
  have p := c.here
  have status := h.status
  rw [res] at status
  have out := e.geometry.workNext
  have data : mappedBytes (mapping a s) (a.b.work .linuxRV + 8) 8 = w := by
    exact (mappedWord out.fit rfl).trans (h.result w (by rw [res]))
  rw [e.caller] at p
  change HasWord s 10 0 at status
  obtain ⟨r0,p0⟩ := one_branch e p (by decide) (target := 190) (lhs := 10) (rhs := 0)
    .ne 6 0 0 (.inr (validReg _ (by decide))) (.inl rfl) status rfl rfl (pc_relative _ _ rfl) rfl
  let b := skipStep load.actualEntry 184 s
  change At (a := a) load b 186 at p0
  have sp : HasWord b 2 (frameBase a.b) := c.sp.skip
  obtain ⟨r1,p1⟩ := one_load8 e p0 (by decide) (src := 2) (dst := 10)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ sp 120 rfl _ (nextAddr a.b).symm
    ⟨by decide,out.aligned,.inr (.inr out.read)⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  change mappedBytes (mapping a b) (a.b.work .linuxRV + 8) 8 = w at data
  rw [data] at r1 p1
  let u1 := regStep load.actualEntry 186 b 10 w
  change At (a := a) load u1 188 at p1
  obtain ⟨r2,p2⟩ := one_jal e p1 (by decide) 4 rfl (dest := 192) (pc_relative _ _ rfl) rfl
  let t := jumpStep load.actualEntry 188 u1 (address load.actualEntry 192)
  change Runs a _ s b at r0
  have run := r0.append (r1.append r2)
  simp only [observe,e.width,reg2 sp,List.cons_append,List.nil_append] at run
  refine ⟨t,?_,⟨⟨⟨?_,((c.sp.skip).regKeep (by decide)).jump,c.bank,c.framed.mem p2.frame rfl⟩,
    c.view,((c.state.skip).regKeep (by decide)).jump,((c.conn.skip).regKeep (by decide)).jump⟩,?_,?_⟩⟩
  · unfold periodOKLog
    rw [e.entry];exact run
  · rw [e.caller];exact p2
  · apply h.keeps.trans
    unfold Across t u1 b jumpStep skipStep regStep stage
    simp [xreg,read_put_other]

  · have v : HasWord u1 10 w := word_set (validReg _ (by decide)) _
    exact v.jump
def periodOverflowLog (p : Buffers) : List Event :=
  [⟨p.entry + 184, 4, []⟩,
   ⟨p.entry + 190, 2, []⟩]

theorem periodOverflowScope (e : Loaded load a) :
    Scoped .linuxRV a.b (periodOverflowLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 390 := rfl
  refine Scoped.cons (g.observed (d := 184) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 190) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem periodOverflow {u : RAMMachine} (e : Loaded load a)
    (h : PeriodBack a x u s) (res : periodResult a x = (2,none)) :
    ∃ t, Runs a (periodOverflowLog a.b) s t ∧ ReturnedPeriod a unset u t := by
  have c := h.ready
  have p := c.here
  have status := h.status
  rw [res] at status
  rw [e.caller] at p
  change HasWord s 10 2 at status
  obtain ⟨r0,p0⟩ := one_branch e p (by decide) (target := 190) (lhs := 10) (rhs := 0)
    .ne 6 2 0 (.inr (validReg _ (by decide))) (.inl rfl) status rfl rfl (pc_relative _ _ rfl) rfl
  let b := jumpStep load.actualEntry 184 s (address load.actualEntry 190)
  change At (a := a) load b 190 at p0
  obtain ⟨r1,p2⟩ := one_addi e p0 (by decide) (src := 0) (dst := 10)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl (-1) rfl
  let t := regStep load.actualEntry 190 b 10 unset
  change Runs a _ s b at r0
  have run := r0.append r1
  simp only [observe,e.width,List.cons_append,List.nil_append] at run
  refine ⟨t,?_,⟨⟨⟨?_,(c.sp.jump).regKeep (by decide),c.bank,c.framed.mem p2.frame rfl⟩,
    c.view,(c.state.jump).regKeep (by decide),(c.conn.jump).regKeep (by decide)⟩,?_,?_⟩⟩
  · unfold periodOverflowLog
    rw [e.entry];exact run
  · rw [e.caller];exact p2
  · apply h.keeps.trans
    unfold Across t b jumpStep regStep stage
    simp [xreg,read_put_other]
  · exact word_set (validReg _ (by decide)) _

end Quic.OnLossTimer.RISCV64
