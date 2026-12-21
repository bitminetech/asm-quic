import Proofs.QuicOnAckRISCV64RecordFlag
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

theorem xori (s : RAMMachine) (imm : BitVec 12) (rs : regidx) (rd : Nat) (v : Address)
    (known : ValidReg rd)
    (source : (rX_bits rs).run s = .ok v s) :
    (execute_ITYPE imm rs (r (BitVec.ofNat 5 rd)) .XORI).run s =
      .ok (.Retire_Success ()) (put s (xreg rd) (word rd (v ^^^ sign_extend (m := 64) imm))) := by
  simp only [execute_ITYPE, run_bind, source, run_pure]
  erw [xregWrite _ rd known _]
  rfl

theorem one_xori {origin : RAMMachine} {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off src dst : Nat} (h : At (origin := origin) (a := a) load s off) (site : off ∈ rvSites)
    {op : instruction} (dec : (decodeAt off).run s = .ok op s)
    (known : ReadableReg src) (writes : WritesReg dst) (allow : duringCall (xreg dst)) (v : Address) (has : HasWord s src v)
    (imm : BitVec 12)
    (encoding : Quic.HeapFree.RISCV64.expand (expand op) = .ITYPE (imm, r (BitVec.ofNat 5 src), r (BitVec.ofNat 5 dst), .XORI)) :
    Runs a [observe (address load.actualEntry off) off s] s
        (regStep load.actualEntry off s dst (v ^^^ sign_extend (m := 64) imm)) ∧
      At (origin := origin) (a := a) load (regStep load.actualEntry off s dst (v ^^^ sign_extend (m := 64) imm)) (off + instructionWidth off) := by
  apply one_reg entry h site dec writes _ (Or.inl allow)
  unfold executeLeaf
  rw [encoding]
  exact xori _ imm _ dst v writes (stage_reads _ _ _ _ known has)

def clearBatchLog (b : Buffers) (v : Address) : List Event :=
  [⟨address b.entry 592,fetchWidth (address b.entry 592) 592,[]⟩,
   ⟨address b.entry 596,fetchWidth (address b.entry 596) 596,[]⟩,
   ⟨address b.entry 600,fetchWidth (address b.entry 600) 600,[(.write,v+16,8)]⟩]

theorem clearBatchScope (e : Loaded l a) (data : RowData a.b u v row) : Scoped .linuxRV a.b (clearBatchLog a.b v) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 592)
    (by change 592 + _ ≤ 752;have := (fw 592).2;omega) (fw 592).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 596)
    (by change 596 + _ ≤ 752;have := (fw 596).2;omega) (fw 596).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 600)
    (by change 600 + _ ≤ 752;have := (fw 600).2;omega) (fw 600).1 (singleAccess
      (x := (.write,v+16,8)) (.inl (data.hit g (d := 16) (by decide))))) ?_
  exact .empty

theorem clearBatch {origin : RAMMachine} (e : Loaded l a) (h : Indexed (origin := origin) l a q k m u z n s 592)
    (pointer : HasWord s 10 v) (source : HasWord s 5 row.info) (mask : HasWord s 6 134217728)
    (data : RowData a.b u v row) :
    ∃ t, Path engine .linuxRV a.b (clearBatchLog a.b v) s t ∧
      Indexed (origin := origin) l a q k m (Quic.StreamFree.Registered.written u (v+16) (row.info &&& 0xfffffffff7ffffff)) z n t 604 ∧
      HasWord t 10 v ∧ HasWord t 5 row.info := by
  have g := e.geometry
  have act := h.sweep.active
  have hit := data.hit g (d := 16) (by decide)
  let u0 := s
  have p0 := act.atSite
  obtain ⟨mv0,p1⟩ := one_xori e p0 (src := 6) (dst := 6) (by decide +kernel)
    (inst592 u0 (e.controls _ p0.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ mask (-1) rfl
  let u1 := regStep l.actualEntry 592 u0 6 (0xfffffffff7ffffff)
  change At (origin := origin) (a := a) l u1 596 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 592,
    fetchWidth (address l.actualEntry 592) 592,[]⟩] u0 u1 at r0
  rw [← e.located.entry] at r0
  have h1 : HasWord u1 6 (0xfffffffff7ffffff) := word_set (validReg _ (by decide)) _
  have info : HasWord u1 5 row.info := source.regKeep (by decide)
  obtain ⟨mv1,p2⟩ := one_and e p1 (lhs := 5) (rhs := 6) (dst := 6) (by decide +kernel)
    (inst596 u1 (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ info h1 rfl
  let u2 := regStep l.actualEntry 596 u1 6 (row.info &&& 0xfffffffff7ffffff)
  change At (origin := origin) (a := a) l u2 600 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 596,
    fetchWidth (address l.actualEntry 596) 596,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have h2 : HasWord u2 6 (row.info &&& 0xfffffffff7ffffff) := word_set (validReg _ (by decide)) _
  have ok : canWrite a.b (v+16) 8 ∧ (v+16).toNat+8 ≤ 2^64 :=
    ⟨⟨by decide,data.align g (d := 16) (by decide) (by decide),.inl hit⟩,subvalid g.state hit⟩
  let t := storeStep l.actualEntry 600 u2 (a.physical (v+16)) 8 ((row.info &&& 0xfffffffff7ffffff).setWidth (8*8))
  have src : HasWord u2 10 v := (pointer.regKeep (by decide)).regKeep (by decide)
  obtain ⟨mv,pc⟩ := one_store8 e p2 (base := 10) (src := 6) (by decide +kernel)
    (inst600 u2 (e.controls _ p2.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ (row.info &&& 0xfffffffff7ffffff) (v+16) src h2 16 rfl rfl ok.1 ok.1.2.1
  have ptr : reg u2 .x10 = v := by
    change u2.regs.get? .x10 = some v at src
    simp [reg,src]
  have r2 := mv.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 600,
    fetchWidth (address l.actualEntry 600) 600,[(.write,reg u2 .x10+16,8)]⟩] u2 t at r2
  rw [← e.located.entry,ptr] at r2
  have mem := slot_store (off := 600) (w := row.info &&& 0xfffffffff7ffffff) (s := u2) e ok
  refine ⟨t,r0.append (r1.append r2),⟨⟨⟨pc,?_,?_,?_,?_,?_,?_,?_⟩,h.sweep.bank.update g hit mem,?_,?_⟩,?_⟩,?_,?_⟩
  all_goals apply HasWord.storeKeep
  all_goals iterate 2 (apply HasWord.regKeep _ (by decide))
  · exact act.sp
  · exact act.arena
  · exact act.ranges
  · exact act.space
  · exact act.count
  · exact act.delay
  · exact act.connection
  · exact h.sweep.batch
  · exact h.sweep.selected
  · exact h.index
  · exact pointer
  · exact source

end Quic.OnAck.RISCV64
