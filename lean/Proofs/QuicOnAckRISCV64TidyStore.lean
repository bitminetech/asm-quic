import Proofs.QuicOnAckRISCV64TidyPrefix
import Expected.QuicOnAckRISCV64TidyEnv

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {origin : RAMMachine}
open Quic.DetectLoss.Registered (Ring)
variable  {n : Nat} {slots : List (Nat × Address)} {t : RAMMachine}

open Quic.RingTidy.RISCV64 (Call ScanFrame ScanScratch prefixNext prefixStage suffixStore suffixStatus
  SuffixFetchGrant SuffixStoreGrant SuffixReturnGrant)
open Quic.DetectLoss.Registered (Ring)
variable {ring : Ring} {n : Nat} {m : Bytes}

theorem PlatformFrame.header (f : PlatformFrame a s) (e : Loaded l a) (pc v : Address)
    {atWord : Address} (ok : canWrite a.b atWord 8) :
    PlatformFrame a (suffixStore s pc (a.physical atWord) v) := by
  have ff := f.stage pc
  have fr := patch_frame e (prefixStage s pc) atWord 8 v ok
  have updated : PlatformFrame a (patch (prefixStage s pc) (a.physical atWord) 8 v) :=
    ⟨fun x fixed => (ff.regs _ fixed).trans (fr.1 x (fun h => fixed (.inl (.inl h)))),
     fun j hit => (ff.ram j hit).trans (fr.2 j hit),fun j hit => fr.retains j (ff.retains j hit)⟩
  exact updated.set .PC (pc+2) (by simp [platformReg,volatileReg,ScratchRegister])

theorem tidyRegs (s : RAMMachine) (addr v : Address) :
    (patchWord s addr v).regs = s.regs := patch_regs s addr 8 v

theorem tidyX10 {v : Address} (h : s.regs.get? .x10 = some v) :
    (rX_bits (r 10)).run s = .ok v s :=
  xregRead s 10 (validReg _ (by decide)) _ h

theorem tidyX13 {v : Address} (h : s.regs.get? .x13 = some v) :
    (rX_bits (r 13)).run s = .ok v s :=
  xregRead s 13 (validReg _ (by decide)) _ h

theorem tidyX14 {v : Address} (h : s.regs.get? .x14 = some v) :
    (rX_bits (r 14)).run s = .ok v s :=
  xregRead s 14 (validReg _ (by decide)) _ h

theorem TidyStart.suffix (f : TidyStart a ring n m slots s) (e : Loaded l a) (z : TidyEnv a) :
    let c := tidyCall a s
    ∀ s : RAMMachine, ScanFrame c.prefix s →
    s.regs.get? .PC = some c.exit →
    s.regs.get? .x13 = some c.finalHead →
    s.regs.get? .x14 = some c.finalCount →
    SuffixStoreGrant c.mapping s c.exit c.metadata 8 c.headPhysical c.finalHead (r 13) 0xe514 0xe918 ∧
    SuffixStoreGrant c.mapping (c.headStored s) (c.exit + 2) c.metadata 16
      c.countPhysical c.finalCount (r 14) 0xe918 0x4501 ∧
    SuffixFetchGrant c.mapping (c.countStored s) (c.exit + 2 + 2) 0x4501 0x8082 ∧
    SuffixReturnGrant c.mapping (c.statusSet s) (c.exit + 2 + 2 + 2) c.target := by
  intro c s sf ip head count
  have ptr : s.regs.get? .x10 = some c.metadata := by
    rw [sf.1 _ (by unfold ScanScratch;decide)]
    simp (disch := decide) only [Call.prefix,Quic.RingTidy.RISCV64.PrefixState,prefixNext,prefixStage,read_put_other]
    exact f.metadata.trans (congrArg some f.pointers.1.symm)
  have link : s.regs.get? .x1 = some c.target := by
    rw [sf.1 _ (by unfold ScanScratch;decide)]
    simp (disch := decide) only [Call.prefix,Quic.RingTidy.RISCV64.PrefixState,prefixNext,prefixStage,read_put_other]
    exact f.link.trans (congrArg some f.pointers.2.2.symm)
  have entry := f.frame.platform
  have fs := f.scanFrame sf
  have loc : c.metadata = a.b.connection + 2200 := f.pointers.1
  have hd : c.metadata+8 = a.b.connection+2208 := by simp [loc,BitVec.add_assoc]
  have ct : c.metadata+16 = a.b.connection+2216 := by simp [loc,BitVec.add_assoc]
  have wh : canWrite a.b (c.metadata + 8) 8 := by
    rw [hd];exact (tidyHeader e (j := 2208) (by decide) (by decide)).2
  have wc : canWrite a.b (c.metadata + 16) 8 := by
    rw [ct];exact (tidyHeader e (j := 2216) (by decide) (by decide)).2
  have first : PlatformFrame a (c.headStored s) := fs.header e c.exit c.finalHead wh
  have both : PlatformFrame a (c.countStored s) := first.header e (c.exit+2) c.finalCount wc
  have status : PlatformFrame a (c.statusSet s) :=
    both.advance (c.exit+2+2) .x10 0 (by simp [platformReg,volatileReg,ScratchRegister])
  have last := status.stage (c.exit+2+2+2)
  have even : Sail.BitVec.access c.target 0 = 0#1 := by
    change Sail.BitVec.access (tidyCall a _).target 0 = 0#1
    rw [f.pointers.2.2]
    apply halfword_aligned_of_toNat
    change (a.b.entry+656).toNat % 2 = 0
    have := e.aligned
    simp only [BitVec.toNat_add,show (656 : Address).toNat = 656 by rfl]
    omega
  have start : c.exit = a.b.child .tidy+34 := rfl
  have e36 : c.exit+2 = a.b.child .tidy+36 := by simp [start,BitVec.add_assoc]
  have e38 : c.exit+2+2 = a.b.child .tidy+38 := by simp [start,BitVec.add_assoc]
  have e40 : c.exit+2+2+2 = a.b.child .tidy+40 := by simp [start,BitVec.add_assoc]
  refine ⟨⟨⟨ip,z.fetch _ _ entry fs ⟨15,by decide⟩,tidyEven z 34 (by decide),(e.live _ fs).2.2.2.2.1⟩,
    tidyX13 ((read_put_other _ _ _ _ (by decide)).trans head),tidyX10 ((read_put_other _ _ _ _ (by decide)).trans ptr),
    wh.2.1,e.words _ (fs.stage c.exit) _ wh⟩,
    ⟨⟨read_put _ _ _,by rw [e36];exact z.fetch _ _ entry first ⟨16,by decide⟩,
    by rw [e36];exact tidyEven z 36 (by decide),(e.live _ first).2.2.2.2.1⟩,
    tidyX14 ?_,tidyX10 ?_,wc.2.1,e.words _ (first.stage (c.exit+2)) _ wc⟩,
    ⟨read_put _ _ _,by rw [e38];exact z.fetch _ _ entry both ⟨17,by decide⟩,
    by rw [e38];exact tidyEven z 38 (by decide),(e.live _ both).2.2.2.2.1⟩,
    ⟨⟨read_put _ _ _,by rw [e40];exact z.fetch _ _ entry status ⟨18,by decide⟩,
    by rw [e40];exact tidyEven z 40 (by decide),(e.live _ status).2.2.2.2.1⟩,
    ?_,even,(e.live _ last).2.2.2.2.1,(e.live _ last).2.2.2.2.2⟩⟩
  all_goals simp (disch := decide) only [Call.statusSet,suffixStatus,prefixNext,Call.countStored,Call.headStored,
     suffixStore,prefixStage,read_put_other,tidyRegs,count,ptr,link]

theorem TidyStart.executionEntry (e : Loaded l a) (z : TidyEnv a)
    (h : TidyStart a ring n m slots s) : RingTidy.RISCV64.FullEntry (tidyCall a s) := by
  obtain ⟨x,y,w⟩ := h.loads e z
  obtain ⟨cap,head,count⟩ := h.dimensions e
  exact ⟨h.records.trans (congrArg some h.pointers.2.1.symm),
    by rw [cap,head];exact (h.shape.start h.nonempty),by rw [count,cap];exact h.shape.bounded,
    x,y,w,h.scanGrant e z,h.suffix e z⟩

end Quic.OnAck.RISCV64
