import Proofs.QuicConnTellRISCV64NextSlot
import Proofs.QuicConnTellVisitWords

noncomputable section
namespace Quic.ConnTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.ConnTell.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 22000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM

variable {origin : RAMMachine}

theorem subReg (s : RAMMachine) (lhs rhs : regidx) (rd : Nat) (x y : Address)
    (known : ValidReg rd)
    (left : (rX_bits lhs).run s = .ok x s) (right : (rX_bits rhs).run s = .ok y s) :
    (execute_RTYPE rhs lhs (r (BitVec.ofNat 5 rd)) .SUB).run s =
      .ok (.Retire_Success ()) (put s (xreg rd) (word rd (x - y))) := by
  simp only [execute_RTYPE, run_bind, left, right, run_pure]
  erw [xregWrite _ rd known _]
  rfl

theorem one_sub {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off lhs rhs dst : Nat} (h : At (origin := origin) (a := a) load s off) (site : off ∈ rvSites)
    {op : instruction} (dec : (decodeAt off).run s = .ok op s)
    (leftKnown : ReadableReg lhs) (rightKnown : ReadableReg rhs) (writes : WritesReg dst) (allow : duringCall (xreg dst))
    (x y : Address) (left : HasWord s lhs x) (right : HasWord s rhs y)
    (encoding : Quic.HeapFree.RISCV64.expand (expand op) = .RTYPE (r (BitVec.ofNat 5 rhs), r (BitVec.ofNat 5 lhs),
      r (BitVec.ofNat 5 dst), .SUB)) :
    let t := regStep load.actualEntry off s dst (x - y)
    Runs a [observe (address load.actualEntry off) off s] s t ∧
      At (origin := origin) (a := a) load t (off + instructionWidth off) := by
  apply one_reg entry h site dec writes _ (Or.inl allow)
  unfold executeLeaf
  rw [encoding]
  exact subReg _ _ _ dst x y writes
    (stage_reads _ _ lhs _ leftKnown left) (stage_reads _ _ rhs _ rightKnown right)

open Quic.StreamFree.Registered (wordAt)
variable {i : Nat} {v : Address} {m : Bytes} {slots : List (Nat × Address)}

def saveOffsetLog (b : Buffers) : List Event :=
  [⟨address b.entry 286,fetchWidth (address b.entry 286) 286,[]⟩,
   ⟨address b.entry 290,fetchWidth (address b.entry 290) 290,[(.write,scratchAt .linuxRV b 16,8)]⟩]

theorem saveOffsetScope (e : Loaded l a) : Scoped .linuxRV a.b (saveOffsetLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 286)
    (by change 286 + _ ≤ 536;have := (fw 286).2;omega) (fw 286).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 290)
    (by change 290 + _ ≤ 536;have := (fw 290).2;omega) (fw 290).1 (singleAccess
      (x := (.write,scratchAt .linuxRV a.b 16,8)) (g.cellWrite (inputFit _)))) ?_
  exact .empty

theorem saveOffset (e : Loaded l a) (act : Active l a s 286)
    (ptr : HasWord s 18 v)
    (bank : Installed .linuxRV a.b m (bytes a s) ((sharedOffset .linuxRV+24,streamWord a.b i)::slots))
    (fresh : VisitSpace .linuxRV slots) :
    ∃ t, Path engine .linuxRV a.b (saveOffsetLog a.b) s t ∧
      Active l a t 292 ∧ HasWord t 18 v ∧
      Installed .linuxRV a.b m (bytes a t) (pairSlots .linuxRV a.b i slots) := by
  have g := e.geometry
  let u0 := s
  have p0 := act.atSite
  obtain ⟨mv0,p1⟩ := one_sub e p0 (lhs := 9) (rhs := 25) (dst := 5) (by decide +kernel)
    (inst286 u0 (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ act.connection act.arena rfl
  rw [arenaDelta] at mv0 p1
  let u1 := regStep l.actualEntry 286 u0 5 (StreamFree.word a.b.layout.conn)
  change At (a := a) l u1 290 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 286,
    fetchWidth (address l.actualEntry 286) 286,[]⟩] u0 u1 at r0
  rw [← e.located.entry] at r0
  have h1 : HasWord u1 5 (StreamFree.word a.b.layout.conn) := word_set (validReg _ (by decide)) _
  have sp1 : HasWord u1 2 (a.b.fp .linuxRV) := act.sp.regKeep (by decide)
  have slot := wordSlot g (d := 128) (by decide) (by decide)
  obtain ⟨mv1,p2⟩ := one_store8 e p1 (base := 2) (src := 5) (by decide +kernel)
    (inst290 u1 (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 128) sp1 h1 128 rfl rfl slot.1 slot.1.2.1
  let u2 := storeStep l.actualEntry 290 u1 (a.physical (cell .linuxRV a.b 128)) 8
    ((StreamFree.word a.b.layout.conn).setWidth (8*8))
  change At (a := a) l u2 292 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 290,fetchWidth (address l.actualEntry 290) 290,
    [(.write,reg u1 .x2+128,8)]⟩] u1 u2 at r1
  rw [← e.located.entry,reg2 sp1] at r1
  have store := slot_store (off := 290) (w := StreamFree.word a.b.layout.conn) (s := u1) e slot
  have keep (j : Nat) (a' : Address) (src : HasWord s j a') (ok : xreg j ≠ .x5) : HasWord u2 j a' := by
    apply HasWord.storeKeep
    exact src.regKeep ok
  exact ⟨u2,r0.append r1,⟨p2,sp1.storeKeep,keep _ _ act.arena (by decide),keep _ _ act.actions (by decide),
    keep _ _ act.reserve (by decide),keep _ _ act.connection (by decide)⟩,
    keep _ _ ptr (by decide),bank.pair g fresh store⟩

def saveReserveLog (b : Buffers) : List Event :=
  [⟨address b.entry 292,fetchWidth (address b.entry 292) 292,[(.read,b.reserve,8)]⟩,
   ⟨address b.entry 296,fetchWidth (address b.entry 296) 296,[(.write,scratchAt .linuxRV b 32,8)]⟩]

theorem saveReserveScope (e : Loaded l a) : Scoped .linuxRV a.b (saveReserveLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 292)
    (by change 292 + _ ≤ 536;have := (fw 292).2;omega) (fw 292).1 (singleAccess
      (x := (.read,a.b.reserve,8)) (g.reserveRead))) ?_
  refine Scoped.cons (g.observed (d := 296)
    (by change 296 + _ ≤ 536;have := (fw 296).2;omega) (fw 296).1 (singleAccess
      (x := (.write,scratchAt .linuxRV a.b 32,8)) (g.cellWrite (reserveFit _)))) ?_
  exact .empty

theorem saveReserve (e : Loaded l a) (act : Active l a s 292)
    (ptr : HasWord s 18 v)
    (bank : Installed .linuxRV a.b m (bytes a s) (pairSlots .linuxRV a.b i slots))
    (fresh : VisitSpace .linuxRV slots) :
    ∃ t, Path engine .linuxRV a.b (saveReserveLog a.b) s t ∧
      Active l a t 298 ∧ HasWord t 18 v ∧
      Installed .linuxRV a.b m (bytes a t) (visitSlots .linuxRV a.b m i slots) := by
  have g := e.geometry
  let u0 := s
  have p0 := act.atSite
  have rd : canRead a.b a.b.reserve 8 := ⟨by decide,g.aligned _ (by simp),g.reserveRead⟩
  have val : mappedBytes (mapping a s) a.b.reserve 8 = wordAt (bytes a s) a.b.reserve :=
    mappedWord g.reserveWord rfl
  obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 19) (dst := 5) (by decide +kernel)
    (inst292 u0 (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ act.reserve 0 rfl
    a.b.reserve (by change a.b.reserve + 0#64 = _;simp) rd (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val] at mv0 p1
  let u1 := regStep l.actualEntry 292 u0 5 (wordAt (bytes a s) a.b.reserve)
  change At (a := a) l u1 296 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 292,fetchWidth (address l.actualEntry 292) 292,
    [(.read,reg s .x19,8)]⟩] u0 u1 at r0
  have loc : reg s .x19 = a.b.reserve := by
    have hv : s.regs.get? .x19 = some a.b.reserve := act.reserve
    simp [reg,hv]
  rw [← e.located.entry,loc] at r0
  have h1 : HasWord u1 5 (wordAt (bytes a s) a.b.reserve) := word_set (validReg _ (by decide)) _
  have sp1 : HasWord u1 2 (a.b.fp .linuxRV) := act.sp.regKeep (by decide)
  have slot := wordSlot g (d := 144) (by decide) (by decide)
  obtain ⟨mv1,p2⟩ := one_store8 e p1 (base := 2) (src := 5) (by decide +kernel)
    (inst296 u1 (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 144) sp1 h1 144 rfl rfl slot.1 slot.1.2.1
  let u2 := storeStep l.actualEntry 296 u1 (a.physical (cell .linuxRV a.b 144)) 8
    ((wordAt (bytes a s) a.b.reserve).setWidth (8*8))
  change At (a := a) l u2 298 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 296,fetchWidth (address l.actualEntry 296) 296,
    [(.write,reg u1 .x2+144,8)]⟩] u1 u2 at r1
  rw [← e.located.entry,reg2 sp1] at r1
  have store := slot_store (off := 296) (w := wordAt (bytes a s) a.b.reserve) (s := u1) e slot
  have keep (j : Nat) (a' : Address) (src : HasWord s j a') (ok : xreg j ≠ .x5) : HasWord u2 j a' := by
    apply HasWord.storeKeep
    exact src.regKeep ok
  exact ⟨u2,r0.append r1,⟨p2,sp1.storeKeep,keep _ _ act.arena (by decide),keep _ _ act.actions (by decide),
    keep _ _ act.reserve (by decide),keep _ _ act.connection (by decide)⟩,
    keep _ _ ptr (by decide),bank.triple g fresh store⟩

end Quic.ConnTell.RISCV64
