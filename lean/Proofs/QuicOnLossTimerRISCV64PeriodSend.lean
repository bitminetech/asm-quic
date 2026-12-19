import Proofs.QuicOnLossTimerRISCV64Call
import Proofs.QuicOnLossTimerRISCV64PeriodBack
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

variable {x : Address}

theorem workAddr (b : Buffers) :
    b.work .linuxRV = frameBase b + 112 := by
  rw [work_eq,← frame_eq _]
  rfl

theorem nextAddr (b : Buffers) :
    b.work .linuxRV + 8 = frameBase b + 120 := by
  rw [workAddr,BitVec.add_assoc];rfl

structure ToPeriod (a : Invocation) (x : Address) (s t : RAMMachine) : Prop where
  child : PeriodStart a x t
  anchor : Anchored a t
  keeps : Across s t

theorem period_target_aligned (e : Loaded load a) :
    (a.b.child .period).toNat % 4 = 0 := by
  have eq : (callSite .linuxRV 5).kind = .period := rfl
  rw [← eq,e.located.child,(a.calls 5).entryIdentity,(e.link 5).1,
      (a.calls 5).elfFixed (.inr (.inr rfl))]
  rfl

def periodSendLog (p : Buffers) : List Event :=
  [⟨p.entry + 170, 2, []⟩,
   ⟨p.entry + 172, 4, []⟩,
   ⟨p.entry + 174, 2, [(.write, frameBase p + 112,8)]⟩,
   ⟨p.entry + 176, 4, []⟩,
   ⟨p.entry + 178, 2, []⟩,
   ⟨p.entry + 180, 4, []⟩]

theorem periodSendScope (e : Loaded load a) :
    Scoped .linuxRV a.b (periodSendLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 390 := rfl
  refine Scoped.cons (g.observed (d := 170) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 172) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 174) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write, frameBase a.b + 112,8) from .inr (frameStore e 112 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 176) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 178) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 180) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem periodSend (e : Loaded load a)
    (c : Ready a s 170) (value : HasWord s 18 (x)) :
    ∃ t, Runs a (periodSendLog a.b) s t ∧ ToPeriod a x s t := by
  have lo := e.geometry.work
  have bank : Saved a (bytes a s) := c.bank
  have p65 := c.here
  rw [e.caller] at p65
  have rhs65 : HasWord s 9 (a.b.connection) := c.conn
  obtain ⟨r65,p66⟩ := one_add e p65 (by decide) (lhs := 0) (rhs := 9) (dst := 10)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl rhs65 rfl
  rw [show (0 : Address) + (a.b.connection) = a.b.connection from BitVec.zero_add _] at r65 p66
  let u66 := regStep load.actualEntry 170 s 10 (a.b.connection)
  change At (a := a) load u66 172 at p66
  have rhs66 : HasWord u66 18 (x) := (value).regKeep (by decide)
  obtain ⟨r66,p67⟩ := one_add e p66 (by decide) (lhs := 0) (rhs := 18) (dst := 11)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl rhs66 rfl
  rw [show (0 : Address) + (x) = x from BitVec.zero_add _] at r66 p67
  let u67 := regStep load.actualEntry 172 u66 11 (x)
  change At (a := a) load u67 174 at p67
  have input : HasWord u67 11 x := word_set (validReg _ (by decide)) _
  have sp : HasWord u67 2 (frameBase a.b) := (c.sp.regKeep (by decide)).regKeep (by decide)
  have wr : canWrite a.b (a.b.work .linuxRV) 8 := ⟨by decide,lo.aligned,.inr lo.write⟩
  obtain ⟨r67,p68⟩ := one_store8 e p67 (by decide) (base := 2) (src := 11)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ x _ sp input 112 rfl (workAddr a.b).symm wr lo.aligned
  let u68 := storeStep load.actualEntry 174 u67 (a.physical (a.b.work .linuxRV)) 8 (x.setWidth 64)
  change At (a := a) load u68 176 at p68
  obtain ⟨fr,bytes0⟩ := store_at e (s := u67) (c.framed.mem p67.frame rfl)
    p68.frame wr (w := x) (off := 174) rfl
  change bytes a u68 = written (bytes a s) _ _ at bytes0
  have bank0 := bank.store e (localWork e) x
  have view0 := c.view.stack e.geometry lo.read x
  rw [←bytes0] at bank0 view0
  have lhs68 : HasWord u68 2 (frameBase a.b) := sp.storeKeep
  obtain ⟨r68,p69⟩ := one_addi e p68 (by decide) (src := 2) (dst := 11) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ lhs68 112 rfl
  let u69 := regStep load.actualEntry 176 u68 11 (frameBase a.b + 112)
  change At (a := a) load u69 178 at p69
  have lhs69 : HasWord u69 2 (frameBase a.b) := (sp.storeKeep).regKeep (by decide)
  obtain ⟨r69,p70⟩ := one_addi e p69 (by decide) (src := 2) (dst := 12) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ lhs69 120 rfl
  let u70 := regStep load.actualEntry 178 u69 12 (frameBase a.b + 120)
  change At (a := a) load u70 180 at p70
  let t := callStep load.actualEntry 180 (a.b.child .period) u70
  obtain ⟨r70,dest,frame,link⟩ := one_call e p70 (by decide) rfl
    (-5140) rfl _ (target5 e) (period_target_aligned e)
  have run := r65.append (r66.append (r67.append (r68.append (r69.append (r70)))))
  simp only [observe,e.width,reg2 sp,List.cons_append,List.nil_append] at run
  have index : mappedBytes (mapping a t) (a.b.work .linuxRV) 8 = x := by
    rw [mappedWord (s := t) (m := bytes a u68) lo.fit rfl,bytes0,wordWritten]
  refine ⟨t,?_,⟨⟨fr.mem frame rfl,dest,link,?_,?_,?_,?_,index⟩,
    ⟨bank0,view0,?_,?_⟩,?_⟩⟩
  · unfold periodSendLog
    rw [e.entry];exact run
  · exact (((sp.storeKeep).regKeep (by decide)).regKeep (by decide)).callKeep (by decide)
  · exact ((((word_set (n := 10) (validReg _ (by decide)) _).regKeep (by decide)).storeKeep.regKeep (by decide)).regKeep (by decide)).callKeep (by decide)
  · rw [workAddr]
    exact ((word_set (n := 11) (validReg _ (by decide)) _).regKeep (by decide)).callKeep (by decide)
  · rw [nextAddr]
    exact (word_set (n := 12) (validReg _ (by decide)) _).callKeep (by decide)
  · exact ((((c.state.regKeep (by decide)).regKeep (by decide)).storeKeep.regKeep (by decide)).regKeep (by decide)).callKeep (by decide)
  · exact ((((c.conn.regKeep (by decide)).regKeep (by decide)).storeKeep.regKeep (by decide)).regKeep (by decide)).callKeep (by decide)
  · unfold Across t u70 u69 u68 u67 u66 callStep regStep storeStep stage
    simp [xreg,read_put_other,patch_regs]

end Quic.OnLossTimer.RISCV64
