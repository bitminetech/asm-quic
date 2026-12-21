import Proofs.QuicOnAckRISCV64Flight

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 22000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}

variable {u : Bytes} {z : Evidence} {v n : Address} {row : Receipt} {rs : List Range}

theorem orReg (s : RAMMachine) (lhs rhs : regidx) (rd : Nat) (x y : Address)
    (known : ValidReg rd)
    (left : (rX_bits lhs).run s = .ok x s) (right : (rX_bits rhs).run s = .ok y s) :
    (execute_RTYPE rhs lhs (r (BitVec.ofNat 5 rd)) .OR).run s =
      .ok (.Retire_Success ()) (put s (xreg rd) (word rd (x ||| y))) := by
  simp only [execute_RTYPE, run_bind, left, right, run_pure]
  erw [xregWrite _ rd known _]
  rfl

theorem one_or {origin : RAMMachine} {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off lhs rhs dst : Nat} (h : At (origin := origin) (a := a) load s off) (site : off ∈ rvSites)
    {op : instruction} (dec : (decodeAt off).run s = .ok op s)
    (leftKnown : ReadableReg lhs) (rightKnown : ReadableReg rhs) (writes : WritesReg dst) (allow : duringCall (xreg dst))
    (x y : Address) (left : HasWord s lhs x) (right : HasWord s rhs y)
    (encoding : Quic.HeapFree.RISCV64.expand (expand op) = .RTYPE (r (BitVec.ofNat 5 rhs), r (BitVec.ofNat 5 lhs),
      r (BitVec.ofNat 5 dst), .OR)) :
    let t := regStep load.actualEntry off s dst (x ||| y)
    Runs a [observe (address load.actualEntry off) off s] s t ∧
      At (origin := origin) (a := a) load t (off + instructionWidth off) := by
  apply one_reg entry h site dec writes _ (Or.inl allow)
  unfold executeLeaf
  rw [encoding]
  exact orReg _ _ _ dst x y writes
    (stage_reads _ _ lhs _ leftKnown left) (stage_reads _ _ rhs _ rightKnown right)


theorem upper418 (e : Loaded l a) (h : At (a := a) l s 418) :
    Runs a [observe (address l.actualEntry 418) 418 s] s
        (regStep l.actualEntry 418 s 6 134217728) ∧
      At (a := a) l (regStep l.actualEntry 418 s 6 134217728) 422 := by
  apply one_reg e h (by decide +kernel) (inst418 s (e.controls _ h.frame).2.2)
    (validReg _ (by decide)) _ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  unfold executeLeaf
  have enc : Quic.HeapFree.RISCV64.expand (expand (instruction.UTYPE (32768,r 6,.LUI))) =
      .UTYPE (32768,r 6,.LUI) := rfl
  change (executeLeaf (.UTYPE (32768,r 6,.LUI))).run _ = _
  unfold executeLeaf
  rw [enc]
  simp only [execute_UTYPE,run_bind,run_pure]
  erw [xregWrite _ 6 (validReg _ (by decide)) _]
  rfl

def setBatchLog (b : Buffers) (v : Address) : List Event :=
  [⟨address b.entry 418,fetchWidth (address b.entry 418) 418,[]⟩,
   ⟨address b.entry 422,fetchWidth (address b.entry 422) 422,[]⟩,
   ⟨address b.entry 426,fetchWidth (address b.entry 426) 426,[(.write,v+16,8)]⟩]

theorem setBatchScope (e : Loaded l a) (data : RowData a.b u v row) : Scoped .linuxRV a.b (setBatchLog a.b v) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 418)
    (by change 418 + _ ≤ 752;have := (fw 418).2;omega) (fw 418).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 422)
    (by change 422 + _ ≤ 752;have := (fw 422).2;omega) (fw 422).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 426)
    (by change 426 + _ ≤ 752;have := (fw 426).2;omega) (fw 426).1 (singleAccess
      (x := (.write,v+16,8)) (.inl (data.hit g (d := 16) (by decide))))) ?_
  exact .empty

theorem setBatch (e : Loaded l a) (h : Candidate l a q k m u z v n row s 418)
    (data : RowData a.b u v row) :
    ∃ t, Path engine .linuxRV a.b (setBatchLog a.b v) s t ∧
      Indexed l a q k m (Quic.StreamFree.Registered.written u (v+16) (row.info ||| 134217728)) z n t 430 ∧
      HasWord t 10 v := by
  have g := e.geometry
  have act := h.cursor.sweep.active
  have hit := data.hit g (d := 16) (by decide)
  let u0 := s
  have p0 := act.atSite
  obtain ⟨mv0,p1⟩ := upper418 e p0
  let u1 := regStep l.actualEntry 418 u0 6 (134217728)
  change At (a := a) l u1 422 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 418,
    fetchWidth (address l.actualEntry 418) 418,[]⟩] u0 u1 at r0
  rw [← e.located.entry] at r0
  have h1 : HasWord u1 6 (134217728) := word_set (validReg _ (by decide)) _
  have info : HasWord u1 5 row.info := h.info.regKeep (by decide)
  obtain ⟨mv1,p2⟩ := one_or e p1 (lhs := 5) (rhs := 6) (dst := 5) (by decide +kernel)
    (inst422 u1 (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ info h1 rfl
  let u2 := regStep l.actualEntry 422 u1 5 (row.info ||| 134217728)
  change At (a := a) l u2 426 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 422,
    fetchWidth (address l.actualEntry 422) 422,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have h2 : HasWord u2 5 (row.info ||| 134217728) := word_set (validReg _ (by decide)) _
  have ok : canWrite a.b (v+16) 8 ∧ (v+16).toNat+8 ≤ 2^64 :=
    ⟨⟨by decide,data.align g (d := 16) (by decide) (by decide),.inl hit⟩,subvalid g.state hit⟩
  let t := storeStep l.actualEntry 426 u2 (a.physical (v+16)) 8 ((row.info ||| 134217728).setWidth (8*8))
  have src : HasWord u2 10 v := (h.ptr.regKeep (by decide)).regKeep (by decide)
  obtain ⟨mv,pc⟩ := one_store8 e p2 (base := 10) (src := 5) (by decide +kernel)
    (inst426 u2 (e.controls _ p2.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ (row.info ||| 134217728) (v+16) src h2 16 rfl rfl ok.1 ok.1.2.1
  have ptr : reg u2 .x10 = v := by
    change u2.regs.get? .x10 = some v at src
    simp [reg,src]
  have r2 := mv.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 426,
    fetchWidth (address l.actualEntry 426) 426,[(.write,reg u2 .x10+16,8)]⟩] u2 t at r2
  rw [← e.located.entry,ptr] at r2
  have mem := slot_store (off := 426) (w := row.info ||| 134217728) (s := u2) e ok
  refine ⟨t,r0.append (r1.append r2),⟨⟨⟨pc,?_,?_,?_,?_,?_,?_,?_⟩,h.cursor.sweep.bank.update g hit mem,?_,?_⟩,?_⟩,?_⟩
  all_goals apply HasWord.storeKeep
  all_goals iterate 2 (apply HasWord.regKeep _ (by decide))
  · exact act.sp
  · exact act.arena
  · exact act.ranges
  · exact act.space
  · exact act.count
  · exact act.delay
  · exact act.connection
  · exact h.cursor.sweep.batch
  · exact h.cursor.sweep.selected
  · exact h.cursor.index
  · exact h.ptr

end Quic.OnAck.RISCV64
