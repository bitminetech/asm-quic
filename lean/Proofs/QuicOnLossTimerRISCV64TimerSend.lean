import Proofs.QuicOnLossTimerRISCV64TimerPublic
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

def lossSendTimerLog (p : Buffers) : List Event :=
  [⟨p.entry + 110, 2, []⟩,
   ⟨p.entry + 112, 4, []⟩,
   ⟨p.entry + 116, 4, []⟩]

theorem lossSendTimerScope (e : Loaded load a) :
    Scoped .linuxRV a.b (lossSendTimerLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 390 := rfl
  refine Scoped.cons (g.observed (d := 110) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 112) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 116) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem lossSendTimer (e : Loaded load a) {m : Bytes}
    (c : Updated a s 110 m) :
    ∃ t, Runs a (lossSendTimerLog a.b) s t ∧ TimerStart a .loss t ∧ TimerSaved a t ∧
      View a.b (bytes a t) m := by
  have p44 := c.here
  rw [e.caller] at p44
  have rhs44 : HasWord s 9 (a.b.connection) := c.conn
  obtain ⟨r44,p45⟩ := one_add e p44 (by decide) (lhs := 0) (rhs := 9) (dst := 10)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl rhs44 rfl
  rw [show (0 : Address) + (a.b.connection) = a.b.connection from BitVec.zero_add _] at r44 p45
  let u45 := regStep load.actualEntry 110 s 10 (a.b.connection)
  change At (a := a) load u45 112 at p45
  have lhs45 : HasWord u45 22 (a.b.state) := (c.state).regKeep (by decide)
  obtain ⟨r45,p46⟩ := one_addi e p45 (by decide) (src := 22) (dst := 11) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ lhs45 208 rfl
  let u46 := regStep load.actualEntry 112 u45 11 (a.b.state + 208)
  change At (a := a) load u46 116 at p46
  have aligned : (a.b.child .timer).toNat % 4 = 0 := by
    have eq : (callSite .linuxRV 3).kind = .timer := rfl
    rw [← eq,e.located.child,(a.calls 3).entryIdentity,(e.link 3).1,
      (a.calls 3).elfFixed (.inr (.inr rfl))]
    rfl
  let t := callStep load.actualEntry 116 (a.b.child .timer) u46
  obtain ⟨r46,dest,frame,link⟩ := one_call e p46 (by decide) rfl (-468) rfl _ (target3 e) aligned
  have run := r44.append (r45.append (r46))
  simp only [observe,e.width,List.cons_append,List.nil_append] at run
  refine ⟨t,?_,⟨c.framed.mem frame rfl,?_,dest,link,?_,?_,?_⟩,⟨c.bank⟩,c.view⟩
  · unfold lossSendTimerLog
    rw [e.entry];exact run
  · exact (((c.conn).regKeep (by decide)).regKeep (by decide)).callKeep (by decide)
  · change HasWord t 2 (a.b.fp .linuxRV - 0#64)
    rw [BitVec.sub_zero,← frame_eq];exact (((c.sp).regKeep (by decide)).regKeep (by decide)).callKeep (by decide)
  · exact ((word_set (n := 10) (validReg _ (by decide)) _).regKeep (by decide)).callKeep (by decide)
  · exact (word_set (n := 11) (validReg _ (by decide)) _).callKeep (by decide)

def probeSendTimerLog (p : Buffers) : List Event :=
  [⟨p.entry + 354, 2, []⟩,
   ⟨p.entry + 356, 4, []⟩,
   ⟨p.entry + 360, 4, []⟩]

theorem probeSendTimerScope (e : Loaded load a) :
    Scoped .linuxRV a.b (probeSendTimerLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 390 := rfl
  refine Scoped.cons (g.observed (d := 354) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 356) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 360) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem probeSendTimer (e : Loaded load a) {m : Bytes}
    (c : Updated a s 354 m) :
    ∃ t, Runs a (probeSendTimerLog a.b) s t ∧ TimerStart a .probe t ∧ TimerSaved a t ∧
      View a.b (bytes a t) m := by
  have p131 := c.here
  rw [e.caller] at p131
  have rhs131 : HasWord s 9 (a.b.connection) := c.conn
  obtain ⟨r131,p132⟩ := one_add e p131 (by decide) (lhs := 0) (rhs := 9) (dst := 10)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl rhs131 rfl
  rw [show (0 : Address) + (a.b.connection) = a.b.connection from BitVec.zero_add _] at r131 p132
  let u132 := regStep load.actualEntry 354 s 10 (a.b.connection)
  change At (a := a) load u132 356 at p132
  have lhs132 : HasWord u132 22 (a.b.state) := (c.state).regKeep (by decide)
  obtain ⟨r132,p133⟩ := one_addi e p132 (by decide) (src := 22) (dst := 11) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ lhs132 208 rfl
  let u133 := regStep load.actualEntry 356 u132 11 (a.b.state + 208)
  change At (a := a) load u133 360 at p133
  have aligned : (a.b.child .timer).toNat % 4 = 0 := by
    have eq : (callSite .linuxRV 3).kind = .timer := rfl
    rw [← eq,e.located.child,(a.calls 3).entryIdentity,(e.link 3).1,
      (a.calls 3).elfFixed (.inr (.inr rfl))]
    rfl
  let t := callStep load.actualEntry 360 (a.b.child .timer) u133
  obtain ⟨r133,dest,frame,link⟩ := one_call e p133 (by decide) rfl (-712) rfl _ (target9 e) aligned
  have run := r131.append (r132.append (r133))
  simp only [observe,e.width,List.cons_append,List.nil_append] at run
  refine ⟨t,?_,⟨c.framed.mem frame rfl,?_,dest,link,?_,?_,?_⟩,⟨c.bank⟩,c.view⟩
  · unfold probeSendTimerLog
    rw [e.entry];exact run
  · exact (((c.conn).regKeep (by decide)).regKeep (by decide)).callKeep (by decide)
  · change HasWord t 2 (a.b.fp .linuxRV - 0#64)
    rw [BitVec.sub_zero,← frame_eq];exact (((c.sp).regKeep (by decide)).regKeep (by decide)).callKeep (by decide)
  · exact ((word_set (n := 10) (validReg _ (by decide)) _).regKeep (by decide)).callKeep (by decide)
  · exact (word_set (n := 11) (validReg _ (by decide)) _).callKeep (by decide)


end Quic.OnLossTimer.RISCV64
