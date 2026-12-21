import Proofs.QuicConnTellRISCV64CopySetup
import Proofs.QuicConnTellRISCV64EndSites
import Proofs.QuicConnTellRISCV64EndingSites
import Proofs.QuicConnTellRISCV64ClosingSites
import Proofs.QuicConnTellRISCV64Compare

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

open Quic.StreamFree.Registered (wordAt written)
variable {record v : Address} {m : Bytes} {slots : List (Nat × Address)}

theorem xori (s : RAMMachine) (imm : BitVec 12) (rs : regidx) (rd : Nat) (v : Address)
    (known : ValidReg rd)
    (source : (rX_bits rs).run s = .ok v s) :
    (execute_ITYPE imm rs (r (BitVec.ofNat 5 rd)) .XORI).run s =
      .ok (.Retire_Success ()) (put s (xreg rd) (word rd (v ^^^ sign_extend (m := 64) imm))) := by
  simp only [execute_ITYPE, run_bind, source, run_pure]
  erw [xregWrite _ rd known _]
  rfl

theorem one_xori {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off src dst : Nat} (h : At (a := a) load s off) (site : off ∈ rvSites)
    {op : instruction} (dec : (decodeAt off).run s = .ok op s)
    (known : ReadableReg src) (writes : WritesReg dst) (allow : duringCall (xreg dst)) (v : Address) (has : HasWord s src v)
    (imm : BitVec 12)
    (encoding : Quic.HeapFree.RISCV64.expand (expand op) = .ITYPE (imm, r (BitVec.ofNat 5 src), r (BitVec.ofNat 5 dst), .XORI)) :
    Runs a [observe (address load.actualEntry off) off s] s
        (regStep load.actualEntry off s dst (v ^^^ sign_extend (m := 64) imm)) ∧
      At (a := a) load (regStep load.actualEntry off s dst (v ^^^ sign_extend (m := 64) imm)) (off + instructionWidth off) := by
  apply one_reg entry h site dec writes _ (Or.inl allow)
  unfold executeLeaf
  rw [encoding]
  exact xori _ imm _ dst v writes (stage_reads _ _ _ _ known has)

theorem ori (s : RAMMachine) (imm : BitVec 12) (rs : regidx) (rd : Nat) (v : Address)
    (known : ValidReg rd)
    (source : (rX_bits rs).run s = .ok v s) :
    (execute_ITYPE imm rs (r (BitVec.ofNat 5 rd)) .ORI).run s =
      .ok (.Retire_Success ()) (put s (xreg rd) (word rd (v ||| sign_extend (m := 64) imm))) := by
  simp only [execute_ITYPE, run_bind, source, run_pure]
  erw [xregWrite _ rd known _]
  rfl

theorem one_ori {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off src dst : Nat} (h : At (a := a) load s off) (site : off ∈ rvSites)
    {op : instruction} (dec : (decodeAt off).run s = .ok op s)
    (known : ReadableReg src) (writes : WritesReg dst) (allow : duringCall (xreg dst)) (v : Address) (has : HasWord s src v)
    (imm : BitVec 12)
    (encoding : Quic.HeapFree.RISCV64.expand (expand op) = .ITYPE (imm, r (BitVec.ofNat 5 src), r (BitVec.ofNat 5 dst), .ORI)) :
    Runs a [observe (address load.actualEntry off) off s] s
        (regStep load.actualEntry off s dst (v ||| sign_extend (m := 64) imm)) ∧
      At (a := a) load (regStep load.actualEntry off s dst (v ||| sign_extend (m := 64) imm)) (off + instructionWidth off) := by
  apply one_reg entry h site dec writes _ (Or.inl allow)
  unfold executeLeaf
  rw [encoding]
  exact ori _ imm _ dst v writes (stage_reads _ _ _ _ known has)

def openingTagLog (b : Buffers) (record : Address) : List Event :=
  [⟨address b.entry 130,fetchWidth (address b.entry 130) 130,[(.read,b.connection+24,8)]⟩,
   ⟨address b.entry 134,fetchWidth (address b.entry 134) 134,[(.write,record+24,8)]⟩]

theorem openingTagScope (e : Loaded l a) (room : RecordRoom a.b record 216) : Scoped .linuxRV a.b (openingTagLog a.b record) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 130)
    (by change 130 + _ ≤ 536;have := (fw 130).2;omega) (fw 130).1 (singleAccess
      (x := (.read,a.b.connection+24,8)) (.inl (g.connRead (d := 24) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 134)
    (by change 134 + _ ≤ 536;have := (fw 134).2;omega) (fw 134).1 (singleAccess
      (x := (.write,record+24,8)) (.inr (.inl (room.field g (i := 24) (by decide)))))) ?_
  exact .empty

theorem putOpeningTag (e : Loaded l a) (act : Active l a s 130)
    (ptr : HasWord s 18 record) (room : RecordRoom a.b record 216)
    (bank : Installed .linuxRV a.b m (bytes a s) slots)
    (input : wordAt (bytes a s) (a.b.connection+24) = v) :
    ∃ t, Path engine .linuxRV a.b (openingTagLog a.b record) s t ∧
      Active l a t 138 ∧ HasWord t 18 record ∧
      Installed .linuxRV a.b (written m (record+24) v) (bytes a t) slots := by
  have g := e.geometry
  have hit := g.connRead (d := 24) (n := 8) (by decide) (by decide)
  have field := room.field g (i := 24) (by decide)
  have wr : writes .linuxRV a.b (record+24) 8 := .inr (.inl field)
  let u0 := s
  have p0 := act.atSite
  have loc : reg u0 .x9+24 = a.b.connection+24 := by
    have h : u0.regs.get? .x9 = some a.b.connection := act.connection
    simp [reg,h]
  have rd : canRead a.b (a.b.connection+24) 8 :=
    ⟨by decide,g.connAligned (d := 24) (by decide) (by decide),.inl hit⟩
  have val : mappedBytes (mapping a u0) (a.b.connection+24) 8 = v :=
    (mappedWord (subvalid g.state hit) rfl).trans input
  obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 9) (dst := 5) (by decide +kernel)
    (inst130 u0 (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ act.connection 24 rfl
    (a.b.connection+24) rfl rd (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val] at mv0 p1
  let u1 := regStep l.actualEntry 130 u0 5 v
  change At (a := a) l u1 134 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 130,fetchWidth (address l.actualEntry 130) 130,
    [(.read,reg u0 .x9+24,8)]⟩] u0 u1 at r0
  rw [← e.located.entry,loc] at r0
  have h1 : HasWord u1 5 v := word_set (validReg _ (by decide)) _
  have hold : HasWord u1 18 record := by
    iterate 1 apply HasWord.regKeep _ (by decide)
    exact ptr
  have ok : canWrite a.b (record+24) 8 :=
    ⟨by decide,room.align g (i := 24) (by decide) (by decide),wr⟩
  obtain ⟨ms,p2⟩ := one_store8 e p1 (base := 18) (src := 5) (by decide +kernel)
    (inst134 u1 (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (record+24) hold h1 24 rfl rfl ok ok.2.1
  let u2 := storeStep l.actualEntry 134 u1 (a.physical (record+24)) 8
    (v.setWidth (8*8))
  change At (a := a) l u2 138 at p2
  have r1 := ms.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 134,fetchWidth (address l.actualEntry 134) 134,
    [(.write,reg u1 .x18+24,8)]⟩] u1 u2 at r1
  have target : reg u1 .x18 = record := by
    have h : u1.regs.get? .x18 = some record := hold
    simp [reg,h]
  rw [← e.located.entry,target] at r1
  have store := slot_store (off := 134) (w := v) (s := u1) e ⟨ok,subvalid g.list field⟩
  refine ⟨u2,r0.append (r1),⟨p2,?_,?_,?_,?_,?_⟩,hold.storeKeep,
    bank.writeList g field store⟩
  all_goals
    apply HasWord.storeKeep
    iterate 1 apply HasWord.regKeep _ (by decide)
    first | exact act.sp | exact act.arena | exact act.actions | exact act.reserve | exact act.connection

def roleLog (b : Buffers) (record : Address) : List Event :=
  [⟨address b.entry 138,fetchWidth (address b.entry 138) 138,[(.read,b.connection+16,8)]⟩,
   ⟨address b.entry 142,fetchWidth (address b.entry 142) 142,[]⟩,
   ⟨address b.entry 146,fetchWidth (address b.entry 146) 146,[(.write,record+32,8)]⟩]

theorem roleScope (e : Loaded l a) (room : RecordRoom a.b record 216) : Scoped .linuxRV a.b (roleLog a.b record) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 138)
    (by change 138 + _ ≤ 536;have := (fw 138).2;omega) (fw 138).1 (singleAccess
      (x := (.read,a.b.connection+16,8)) (.inl (g.connRead (d := 16) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 142)
    (by change 142 + _ ≤ 536;have := (fw 142).2;omega) (fw 142).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 146)
    (by change 146 + _ ≤ 536;have := (fw 146).2;omega) (fw 146).1 (singleAccess
      (x := (.write,record+32,8)) (.inr (.inl (room.field g (i := 32) (by decide)))))) ?_
  exact .empty

theorem putRole (e : Loaded l a) (act : Active l a s 138)
    (ptr : HasWord s 18 record) (room : RecordRoom a.b record 216)
    (bank : Installed .linuxRV a.b m (bytes a s) slots)
    (input : wordAt (bytes a s) (a.b.connection+16) = v) :
    ∃ t, Path engine .linuxRV a.b (roleLog a.b record) s t ∧
      Active l a t 150 ∧ HasWord t 18 record ∧
      Installed .linuxRV a.b (written m (record+32) (v ^^^ 1)) (bytes a t) slots := by
  have g := e.geometry
  have hit := g.connRead (d := 16) (n := 8) (by decide) (by decide)
  have field := room.field g (i := 32) (by decide)
  have wr : writes .linuxRV a.b (record+32) 8 := .inr (.inl field)
  let u0 := s
  have p0 := act.atSite
  have loc : reg u0 .x9+16 = a.b.connection+16 := by
    have h : u0.regs.get? .x9 = some a.b.connection := act.connection
    simp [reg,h]
  have rd : canRead a.b (a.b.connection+16) 8 :=
    ⟨by decide,g.connAligned (d := 16) (by decide) (by decide),.inl hit⟩
  have val : mappedBytes (mapping a u0) (a.b.connection+16) 8 = v :=
    (mappedWord (subvalid g.state hit) rfl).trans input
  obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 9) (dst := 5) (by decide +kernel)
    (inst138 u0 (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ act.connection 16 rfl
    (a.b.connection+16) rfl rd (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val] at mv0 p1
  let u1 := regStep l.actualEntry 138 u0 5 v
  change At (a := a) l u1 142 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 138,fetchWidth (address l.actualEntry 138) 138,
    [(.read,reg u0 .x9+16,8)]⟩] u0 u1 at r0
  rw [← e.located.entry,loc] at r0
  have h1 : HasWord u1 5 v := word_set (validReg _ (by decide)) _
  obtain ⟨mv1,p2⟩ := one_xori e (off := 142) p1 (src := 5) (dst := 5) (by decide +kernel)
    (inst142 u1 (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h1 1 rfl
  let u2 := regStep l.actualEntry 142 u1 5 ((v ^^^ 1))
  change At (a := a) l u2 146 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 142,
    fetchWidth (address l.actualEntry 142) 142,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have h2 : HasWord u2 5 ((v ^^^ 1)) := word_set (validReg _ (by decide)) _
  have hold : HasWord u2 18 record := by
    iterate 2 apply HasWord.regKeep _ (by decide)
    exact ptr
  have ok : canWrite a.b (record+32) 8 :=
    ⟨by decide,room.align g (i := 32) (by decide) (by decide),wr⟩
  obtain ⟨ms,p3⟩ := one_store8 e p2 (base := 18) (src := 5) (by decide +kernel)
    (inst146 u2 (e.controls _ p2.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (record+32) hold h2 32 rfl rfl ok ok.2.1
  let u3 := storeStep l.actualEntry 146 u2 (a.physical (record+32)) 8
    ((v ^^^ 1).setWidth (8*8))
  change At (a := a) l u3 150 at p3
  have r2 := ms.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 146,fetchWidth (address l.actualEntry 146) 146,
    [(.write,reg u2 .x18+32,8)]⟩] u2 u3 at r2
  have target : reg u2 .x18 = record := by
    have h : u2.regs.get? .x18 = some record := hold
    simp [reg,h]
  rw [← e.located.entry,target] at r2
  have store := slot_store (off := 146) (w := (v ^^^ 1)) (s := u2) e ⟨ok,subvalid g.list field⟩
  refine ⟨u3,r0.append (r1.append (r2)),⟨p3,?_,?_,?_,?_,?_⟩,hold.storeKeep,
    bank.writeList g field store⟩
  all_goals
    apply HasWord.storeKeep
    iterate 2 apply HasWord.regKeep _ (by decide)
    first | exact act.sp | exact act.arena | exact act.actions | exact act.reserve | exact act.connection

def socketLog (b : Buffers) (record : Address) : List Event :=
  [⟨address b.entry 150,fetchWidth (address b.entry 150) 150,[(.read,b.connection+32,8)]⟩,
   ⟨address b.entry 154,fetchWidth (address b.entry 154) 154,[(.write,record+40,8)]⟩]

theorem socketScope (e : Loaded l a) (room : RecordRoom a.b record 216) : Scoped .linuxRV a.b (socketLog a.b record) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 150)
    (by change 150 + _ ≤ 536;have := (fw 150).2;omega) (fw 150).1 (singleAccess
      (x := (.read,a.b.connection+32,8)) (.inl (g.connRead (d := 32) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 154)
    (by change 154 + _ ≤ 536;have := (fw 154).2;omega) (fw 154).1 (singleAccess
      (x := (.write,record+40,8)) (.inr (.inl (room.field g (i := 40) (by decide)))))) ?_
  exact .empty

theorem putSocket (e : Loaded l a) (act : Active l a s 150)
    (ptr : HasWord s 18 record) (room : RecordRoom a.b record 216)
    (bank : Installed .linuxRV a.b m (bytes a s) slots)
    (input : wordAt (bytes a s) (a.b.connection+32) = v) :
    ∃ t, Path engine .linuxRV a.b (socketLog a.b record) s t ∧
      Active l a t 158 ∧ HasWord t 18 record ∧
      Installed .linuxRV a.b (written m (record+40) v) (bytes a t) slots := by
  have g := e.geometry
  have hit := g.connRead (d := 32) (n := 8) (by decide) (by decide)
  have field := room.field g (i := 40) (by decide)
  have wr : writes .linuxRV a.b (record+40) 8 := .inr (.inl field)
  let u0 := s
  have p0 := act.atSite
  have loc : reg u0 .x9+32 = a.b.connection+32 := by
    have h : u0.regs.get? .x9 = some a.b.connection := act.connection
    simp [reg,h]
  have rd : canRead a.b (a.b.connection+32) 8 :=
    ⟨by decide,g.connAligned (d := 32) (by decide) (by decide),.inl hit⟩
  have val : mappedBytes (mapping a u0) (a.b.connection+32) 8 = v :=
    (mappedWord (subvalid g.state hit) rfl).trans input
  obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 9) (dst := 5) (by decide +kernel)
    (inst150 u0 (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ act.connection 32 rfl
    (a.b.connection+32) rfl rd (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val] at mv0 p1
  let u1 := regStep l.actualEntry 150 u0 5 v
  change At (a := a) l u1 154 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 150,fetchWidth (address l.actualEntry 150) 150,
    [(.read,reg u0 .x9+32,8)]⟩] u0 u1 at r0
  rw [← e.located.entry,loc] at r0
  have h1 : HasWord u1 5 v := word_set (validReg _ (by decide)) _
  have hold : HasWord u1 18 record := by
    iterate 1 apply HasWord.regKeep _ (by decide)
    exact ptr
  have ok : canWrite a.b (record+40) 8 :=
    ⟨by decide,room.align g (i := 40) (by decide) (by decide),wr⟩
  obtain ⟨ms,p2⟩ := one_store8 e p1 (base := 18) (src := 5) (by decide +kernel)
    (inst154 u1 (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (record+40) hold h1 40 rfl rfl ok ok.2.1
  let u2 := storeStep l.actualEntry 154 u1 (a.physical (record+40)) 8
    (v.setWidth (8*8))
  change At (a := a) l u2 158 at p2
  have r1 := ms.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 154,fetchWidth (address l.actualEntry 154) 154,
    [(.write,reg u1 .x18+40,8)]⟩] u1 u2 at r1
  have target : reg u1 .x18 = record := by
    have h : u1.regs.get? .x18 = some record := hold
    simp [reg,h]
  rw [← e.located.entry,target] at r1
  have store := slot_store (off := 154) (w := v) (s := u1) e ⟨ok,subvalid g.list field⟩
  refine ⟨u2,r0.append (r1),⟨p2,?_,?_,?_,?_,?_⟩,hold.storeKeep,
    bank.writeList g field store⟩
  all_goals
    apply HasWord.storeKeep
    iterate 1 apply HasWord.regKeep _ (by decide)
    first | exact act.sp | exact act.arena | exact act.actions | exact act.reserve | exact act.connection

def keySizeLog (b : Buffers) (record : Address) : List Event :=
  [⟨address b.entry 178,fetchWidth (address b.entry 178) 178,[]⟩,
   ⟨address b.entry 182,fetchWidth (address b.entry 182) 182,[(.read,b.connection+2384,8)]⟩,
   ⟨address b.entry 186,fetchWidth (address b.entry 186) 186,[(.write,record+80,8)]⟩]

theorem keySizeScope (e : Loaded l a) (room : RecordRoom a.b record 216) : Scoped .linuxRV a.b (keySizeLog a.b record) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 178)
    (by change 178 + _ ≤ 536;have := (fw 178).2;omega) (fw 178).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 182)
    (by change 182 + _ ≤ 536;have := (fw 182).2;omega) (fw 182).1 (singleAccess
      (x := (.read,a.b.connection+2384,8)) (.inl (g.connRead (d := 2384) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 186)
    (by change 186 + _ ≤ 536;have := (fw 186).2;omega) (fw 186).1 (singleAccess
      (x := (.write,record+80,8)) (.inr (.inl (room.field g (i := 80) (by decide)))))) ?_
  exact .empty

theorem putKeySize (e : Loaded l a) (act : Active l a s 178)
    (ptr : HasWord s 18 record) (room : RecordRoom a.b record 216)
    (bank : Installed .linuxRV a.b m (bytes a s) slots)
    (input : wordAt (bytes a s) (a.b.connection+2384) = v) :
    ∃ t, Path engine .linuxRV a.b (keySizeLog a.b record) s t ∧
      Active l a t 190 ∧ HasWord t 18 record ∧ HasWord t 12 v ∧
      Installed .linuxRV a.b (written m (record+80) v) (bytes a t) slots := by
  have g := e.geometry
  have hit := g.connRead (d := 2384) (n := 8) (by decide) (by decide)
  have field := room.field g (i := 80) (by decide)
  have wr : writes .linuxRV a.b (record+80) 8 := .inr (.inl field)
  let u0 := s
  have p0 := act.atSite
  obtain ⟨mv0,p1⟩ := one_addi e (off := 178) p0 (src := 9) (dst := 31) (by decide +kernel)
    (inst178 u0 (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ act.connection 2047 rfl
  let u1 := regStep l.actualEntry 178 u0 31 (a.b.connection+2047)
  change At (a := a) l u1 182 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 178,
    fetchWidth (address l.actualEntry 178) 178,[]⟩] u0 u1 at r0
  rw [← e.located.entry] at r0
  have h1 : HasWord u1 31 (a.b.connection+2047) := word_set (validReg _ (by decide)) _
  have loc : reg u1 .x31+337 = a.b.connection+2384 := by
    have h : u1.regs.get? .x31 = some (a.b.connection+2047) := h1
    simp [reg,h,BitVec.add_assoc]
  have rd : canRead a.b (a.b.connection+2384) 8 :=
    ⟨by decide,g.connAligned (d := 2384) (by decide) (by decide),.inl hit⟩
  have val : mappedBytes (mapping a u1) (a.b.connection+2384) 8 = v :=
    (mappedWord (subvalid g.state hit) rfl).trans input
  obtain ⟨mv1,p2⟩ := one_load8 e p1 (src := 31) (dst := 12) (by decide +kernel)
    (inst182 u1 (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ h1 337 rfl
    (a.b.connection+2384) (by rw [BitVec.add_assoc];rfl) rd (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val] at mv1 p2
  let u2 := regStep l.actualEntry 182 u1 12 v
  change At (a := a) l u2 186 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 182,fetchWidth (address l.actualEntry 182) 182,
    [(.read,reg u1 .x31+337,8)]⟩] u1 u2 at r1
  rw [← e.located.entry,loc] at r1
  have h2 : HasWord u2 12 v := word_set (validReg _ (by decide)) _
  have hold : HasWord u2 18 record := by
    iterate 2 apply HasWord.regKeep _ (by decide)
    exact ptr
  have ok : canWrite a.b (record+80) 8 :=
    ⟨by decide,room.align g (i := 80) (by decide) (by decide),wr⟩
  obtain ⟨ms,p3⟩ := one_store8 e p2 (base := 18) (src := 12) (by decide +kernel)
    (inst186 u2 (e.controls _ p2.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (record+80) hold h2 80 rfl rfl ok ok.2.1
  let u3 := storeStep l.actualEntry 186 u2 (a.physical (record+80)) 8
    (v.setWidth (8*8))
  change At (a := a) l u3 190 at p3
  have r2 := ms.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 186,fetchWidth (address l.actualEntry 186) 186,
    [(.write,reg u2 .x18+80,8)]⟩] u2 u3 at r2
  have target : reg u2 .x18 = record := by
    have h : u2.regs.get? .x18 = some record := hold
    simp [reg,h]
  rw [← e.located.entry,target] at r2
  have store := slot_store (off := 186) (w := v) (s := u2) e ⟨ok,subvalid g.list field⟩
  refine ⟨u3,r0.append (r1.append (r2)),⟨p3,?_,?_,?_,?_,?_⟩,hold.storeKeep,h2.storeKeep,
    bank.writeList g field store⟩
  all_goals
    apply HasWord.storeKeep
    iterate 2 apply HasWord.regKeep _ (by decide)
    first | exact act.sp | exact act.arena | exact act.actions | exact act.reserve | exact act.connection

def failureTagLog (b : Buffers) (record : Address) : List Event :=
  [⟨address b.entry 398,fetchWidth (address b.entry 398) 398,[(.read,b.connection+24,8)]⟩,
   ⟨address b.entry 402,fetchWidth (address b.entry 402) 402,[(.write,record+24,8)]⟩]

theorem failureTagScope (e : Loaded l a) (room : RecordRoom a.b record 48) : Scoped .linuxRV a.b (failureTagLog a.b record) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 398)
    (by change 398 + _ ≤ 536;have := (fw 398).2;omega) (fw 398).1 (singleAccess
      (x := (.read,a.b.connection+24,8)) (.inl (g.connRead (d := 24) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 402)
    (by change 402 + _ ≤ 536;have := (fw 402).2;omega) (fw 402).1 (singleAccess
      (x := (.write,record+24,8)) (.inr (.inl (room.field g (i := 24) (by decide)))))) ?_
  exact .empty

theorem putFailureTag (e : Loaded l a) (act : Active l a s 398)
    (ptr : HasWord s 18 record) (room : RecordRoom a.b record 48)
    (bank : Installed .linuxRV a.b m (bytes a s) slots)
    (input : wordAt (bytes a s) (a.b.connection+24) = v) :
    ∃ t, Path engine .linuxRV a.b (failureTagLog a.b record) s t ∧
      Active l a t 406 ∧ HasWord t 18 record ∧
      Installed .linuxRV a.b (written m (record+24) v) (bytes a t) slots := by
  have g := e.geometry
  have hit := g.connRead (d := 24) (n := 8) (by decide) (by decide)
  have field := room.field g (i := 24) (by decide)
  have wr : writes .linuxRV a.b (record+24) 8 := .inr (.inl field)
  let u0 := s
  have p0 := act.atSite
  have loc : reg u0 .x9+24 = a.b.connection+24 := by
    have h : u0.regs.get? .x9 = some a.b.connection := act.connection
    simp [reg,h]
  have rd : canRead a.b (a.b.connection+24) 8 :=
    ⟨by decide,g.connAligned (d := 24) (by decide) (by decide),.inl hit⟩
  have val : mappedBytes (mapping a u0) (a.b.connection+24) 8 = v :=
    (mappedWord (subvalid g.state hit) rfl).trans input
  obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 9) (dst := 5) (by decide +kernel)
    (inst398 u0 (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ act.connection 24 rfl
    (a.b.connection+24) rfl rd (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val] at mv0 p1
  let u1 := regStep l.actualEntry 398 u0 5 v
  change At (a := a) l u1 402 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 398,fetchWidth (address l.actualEntry 398) 398,
    [(.read,reg u0 .x9+24,8)]⟩] u0 u1 at r0
  rw [← e.located.entry,loc] at r0
  have h1 : HasWord u1 5 v := word_set (validReg _ (by decide)) _
  have hold : HasWord u1 18 record := by
    iterate 1 apply HasWord.regKeep _ (by decide)
    exact ptr
  have ok : canWrite a.b (record+24) 8 :=
    ⟨by decide,room.align g (i := 24) (by decide) (by decide),wr⟩
  obtain ⟨ms,p2⟩ := one_store8 e p1 (base := 18) (src := 5) (by decide +kernel)
    (inst402 u1 (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (record+24) hold h1 24 rfl rfl ok ok.2.1
  let u2 := storeStep l.actualEntry 402 u1 (a.physical (record+24)) 8
    (v.setWidth (8*8))
  change At (a := a) l u2 406 at p2
  have r1 := ms.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 402,fetchWidth (address l.actualEntry 402) 402,
    [(.write,reg u1 .x18+24,8)]⟩] u1 u2 at r1
  have target : reg u1 .x18 = record := by
    have h : u1.regs.get? .x18 = some record := hold
    simp [reg,h]
  rw [← e.located.entry,target] at r1
  have store := slot_store (off := 402) (w := v) (s := u1) e ⟨ok,subvalid g.list field⟩
  refine ⟨u2,r0.append (r1),⟨p2,?_,?_,?_,?_,?_⟩,hold.storeKeep,
    bank.writeList g field store⟩
  all_goals
    apply HasWord.storeKeep
    iterate 1 apply HasWord.regKeep _ (by decide)
    first | exact act.sp | exact act.arena | exact act.actions | exact act.reserve | exact act.connection

def closingTagLog (b : Buffers) (record : Address) : List Event :=
  [⟨address b.entry 468,fetchWidth (address b.entry 468) 468,[(.read,b.connection+24,8)]⟩,
   ⟨address b.entry 472,fetchWidth (address b.entry 472) 472,[(.write,record+24,8)]⟩]

theorem closingTagScope (e : Loaded l a) (room : RecordRoom a.b record 48) : Scoped .linuxRV a.b (closingTagLog a.b record) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 468)
    (by change 468 + _ ≤ 536;have := (fw 468).2;omega) (fw 468).1 (singleAccess
      (x := (.read,a.b.connection+24,8)) (.inl (g.connRead (d := 24) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 472)
    (by change 472 + _ ≤ 536;have := (fw 472).2;omega) (fw 472).1 (singleAccess
      (x := (.write,record+24,8)) (.inr (.inl (room.field g (i := 24) (by decide)))))) ?_
  exact .empty

theorem putClosingTag (e : Loaded l a) (act : Active l a s 468)
    (ptr : HasWord s 18 record) (room : RecordRoom a.b record 48)
    (bank : Installed .linuxRV a.b m (bytes a s) slots)
    (input : wordAt (bytes a s) (a.b.connection+24) = v) :
    ∃ t, Path engine .linuxRV a.b (closingTagLog a.b record) s t ∧
      Active l a t 476 ∧ HasWord t 18 record ∧
      Installed .linuxRV a.b (written m (record+24) v) (bytes a t) slots := by
  have g := e.geometry
  have hit := g.connRead (d := 24) (n := 8) (by decide) (by decide)
  have field := room.field g (i := 24) (by decide)
  have wr : writes .linuxRV a.b (record+24) 8 := .inr (.inl field)
  let u0 := s
  have p0 := act.atSite
  have loc : reg u0 .x9+24 = a.b.connection+24 := by
    have h : u0.regs.get? .x9 = some a.b.connection := act.connection
    simp [reg,h]
  have rd : canRead a.b (a.b.connection+24) 8 :=
    ⟨by decide,g.connAligned (d := 24) (by decide) (by decide),.inl hit⟩
  have val : mappedBytes (mapping a u0) (a.b.connection+24) 8 = v :=
    (mappedWord (subvalid g.state hit) rfl).trans input
  obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 9) (dst := 5) (by decide +kernel)
    (inst468 u0 (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ act.connection 24 rfl
    (a.b.connection+24) rfl rd (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val] at mv0 p1
  let u1 := regStep l.actualEntry 468 u0 5 v
  change At (a := a) l u1 472 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 468,fetchWidth (address l.actualEntry 468) 468,
    [(.read,reg u0 .x9+24,8)]⟩] u0 u1 at r0
  rw [← e.located.entry,loc] at r0
  have h1 : HasWord u1 5 v := word_set (validReg _ (by decide)) _
  have hold : HasWord u1 18 record := by
    iterate 1 apply HasWord.regKeep _ (by decide)
    exact ptr
  have ok : canWrite a.b (record+24) 8 :=
    ⟨by decide,room.align g (i := 24) (by decide) (by decide),wr⟩
  obtain ⟨ms,p2⟩ := one_store8 e p1 (base := 18) (src := 5) (by decide +kernel)
    (inst472 u1 (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (record+24) hold h1 24 rfl rfl ok ok.2.1
  let u2 := storeStep l.actualEntry 472 u1 (a.physical (record+24)) 8
    (v.setWidth (8*8))
  change At (a := a) l u2 476 at p2
  have r1 := ms.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 472,fetchWidth (address l.actualEntry 472) 472,
    [(.write,reg u1 .x18+24,8)]⟩] u1 u2 at r1
  have target : reg u1 .x18 = record := by
    have h : u1.regs.get? .x18 = some record := hold
    simp [reg,h]
  rw [← e.located.entry,target] at r1
  have store := slot_store (off := 472) (w := v) (s := u1) e ⟨ok,subvalid g.list field⟩
  refine ⟨u2,r0.append (r1),⟨p2,?_,?_,?_,?_,?_⟩,hold.storeKeep,
    bank.writeList g field store⟩
  all_goals
    apply HasWord.storeKeep
    iterate 1 apply HasWord.regKeep _ (by decide)
    first | exact act.sp | exact act.arena | exact act.actions | exact act.reserve | exact act.connection

def reasonLog (b : Buffers) (record : Address) : List Event :=
  [⟨address b.entry 476,fetchWidth (address b.entry 476) 476,[(.read,b.connection+88,8)]⟩,
   ⟨address b.entry 480,fetchWidth (address b.entry 480) 480,[(.write,record+32,8)]⟩]

theorem reasonScope (e : Loaded l a) (room : RecordRoom a.b record 48) : Scoped .linuxRV a.b (reasonLog a.b record) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 476)
    (by change 476 + _ ≤ 536;have := (fw 476).2;omega) (fw 476).1 (singleAccess
      (x := (.read,a.b.connection+88,8)) (.inl (g.connRead (d := 88) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 480)
    (by change 480 + _ ≤ 536;have := (fw 480).2;omega) (fw 480).1 (singleAccess
      (x := (.write,record+32,8)) (.inr (.inl (room.field g (i := 32) (by decide)))))) ?_
  exact .empty

theorem putReason (e : Loaded l a) (act : Active l a s 476)
    (ptr : HasWord s 18 record) (room : RecordRoom a.b record 48)
    (bank : Installed .linuxRV a.b m (bytes a s) slots)
    (input : wordAt (bytes a s) (a.b.connection+88) = v) :
    ∃ t, Path engine .linuxRV a.b (reasonLog a.b record) s t ∧
      Active l a t 484 ∧ HasWord t 18 record ∧
      Installed .linuxRV a.b (written m (record+32) v) (bytes a t) slots := by
  have g := e.geometry
  have hit := g.connRead (d := 88) (n := 8) (by decide) (by decide)
  have field := room.field g (i := 32) (by decide)
  have wr : writes .linuxRV a.b (record+32) 8 := .inr (.inl field)
  let u0 := s
  have p0 := act.atSite
  have loc : reg u0 .x9+88 = a.b.connection+88 := by
    have h : u0.regs.get? .x9 = some a.b.connection := act.connection
    simp [reg,h]
  have rd : canRead a.b (a.b.connection+88) 8 :=
    ⟨by decide,g.connAligned (d := 88) (by decide) (by decide),.inl hit⟩
  have val : mappedBytes (mapping a u0) (a.b.connection+88) 8 = v :=
    (mappedWord (subvalid g.state hit) rfl).trans input
  obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 9) (dst := 5) (by decide +kernel)
    (inst476 u0 (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ act.connection 88 rfl
    (a.b.connection+88) rfl rd (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val] at mv0 p1
  let u1 := regStep l.actualEntry 476 u0 5 v
  change At (a := a) l u1 480 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 476,fetchWidth (address l.actualEntry 476) 476,
    [(.read,reg u0 .x9+88,8)]⟩] u0 u1 at r0
  rw [← e.located.entry,loc] at r0
  have h1 : HasWord u1 5 v := word_set (validReg _ (by decide)) _
  have hold : HasWord u1 18 record := by
    iterate 1 apply HasWord.regKeep _ (by decide)
    exact ptr
  have ok : canWrite a.b (record+32) 8 :=
    ⟨by decide,room.align g (i := 32) (by decide) (by decide),wr⟩
  obtain ⟨ms,p2⟩ := one_store8 e p1 (base := 18) (src := 5) (by decide +kernel)
    (inst480 u1 (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (record+32) hold h1 32 rfl rfl ok ok.2.1
  let u2 := storeStep l.actualEntry 480 u1 (a.physical (record+32)) 8
    (v.setWidth (8*8))
  change At (a := a) l u2 484 at p2
  have r1 := ms.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 480,fetchWidth (address l.actualEntry 480) 480,
    [(.write,reg u1 .x18+32,8)]⟩] u1 u2 at r1
  have target : reg u1 .x18 = record := by
    have h : u1.regs.get? .x18 = some record := hold
    simp [reg,h]
  rw [← e.located.entry,target] at r1
  have store := slot_store (off := 480) (w := v) (s := u1) e ⟨ok,subvalid g.list field⟩
  refine ⟨u2,r0.append (r1),⟨p2,?_,?_,?_,?_,?_⟩,hold.storeKeep,
    bank.writeList g field store⟩
  all_goals
    apply HasWord.storeKeep
    iterate 1 apply HasWord.regKeep _ (by decide)
    first | exact act.sp | exact act.arena | exact act.actions | exact act.reserve | exact act.connection

def errorLog (b : Buffers) (record : Address) : List Event :=
  [⟨address b.entry 484,fetchWidth (address b.entry 484) 484,[(.read,b.connection+80,8)]⟩,
   ⟨address b.entry 488,fetchWidth (address b.entry 488) 488,[(.write,record+40,8)]⟩]

theorem errorScope (e : Loaded l a) (room : RecordRoom a.b record 48) : Scoped .linuxRV a.b (errorLog a.b record) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 484)
    (by change 484 + _ ≤ 536;have := (fw 484).2;omega) (fw 484).1 (singleAccess
      (x := (.read,a.b.connection+80,8)) (.inl (g.connRead (d := 80) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 488)
    (by change 488 + _ ≤ 536;have := (fw 488).2;omega) (fw 488).1 (singleAccess
      (x := (.write,record+40,8)) (.inr (.inl (room.field g (i := 40) (by decide)))))) ?_
  exact .empty

theorem putError (e : Loaded l a) (act : Active l a s 484)
    (ptr : HasWord s 18 record) (room : RecordRoom a.b record 48)
    (bank : Installed .linuxRV a.b m (bytes a s) slots)
    (input : wordAt (bytes a s) (a.b.connection+80) = v) :
    ∃ t, Path engine .linuxRV a.b (errorLog a.b record) s t ∧
      Active l a t 492 ∧ HasWord t 18 record ∧
      Installed .linuxRV a.b (written m (record+40) v) (bytes a t) slots := by
  have g := e.geometry
  have hit := g.connRead (d := 80) (n := 8) (by decide) (by decide)
  have field := room.field g (i := 40) (by decide)
  have wr : writes .linuxRV a.b (record+40) 8 := .inr (.inl field)
  let u0 := s
  have p0 := act.atSite
  have loc : reg u0 .x9+80 = a.b.connection+80 := by
    have h : u0.regs.get? .x9 = some a.b.connection := act.connection
    simp [reg,h]
  have rd : canRead a.b (a.b.connection+80) 8 :=
    ⟨by decide,g.connAligned (d := 80) (by decide) (by decide),.inl hit⟩
  have val : mappedBytes (mapping a u0) (a.b.connection+80) 8 = v :=
    (mappedWord (subvalid g.state hit) rfl).trans input
  obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 9) (dst := 5) (by decide +kernel)
    (inst484 u0 (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ act.connection 80 rfl
    (a.b.connection+80) rfl rd (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val] at mv0 p1
  let u1 := regStep l.actualEntry 484 u0 5 v
  change At (a := a) l u1 488 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 484,fetchWidth (address l.actualEntry 484) 484,
    [(.read,reg u0 .x9+80,8)]⟩] u0 u1 at r0
  rw [← e.located.entry,loc] at r0
  have h1 : HasWord u1 5 v := word_set (validReg _ (by decide)) _
  have hold : HasWord u1 18 record := by
    iterate 1 apply HasWord.regKeep _ (by decide)
    exact ptr
  have ok : canWrite a.b (record+40) 8 :=
    ⟨by decide,room.align g (i := 40) (by decide) (by decide),wr⟩
  obtain ⟨ms,p2⟩ := one_store8 e p1 (base := 18) (src := 5) (by decide +kernel)
    (inst488 u1 (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (record+40) hold h1 40 rfl rfl ok ok.2.1
  let u2 := storeStep l.actualEntry 488 u1 (a.physical (record+40)) 8
    (v.setWidth (8*8))
  change At (a := a) l u2 492 at p2
  have r1 := ms.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 488,fetchWidth (address l.actualEntry 488) 488,
    [(.write,reg u1 .x18+40,8)]⟩] u1 u2 at r1
  have target : reg u1 .x18 = record := by
    have h : u1.regs.get? .x18 = some record := hold
    simp [reg,h]
  rw [← e.located.entry,target] at r1
  have store := slot_store (off := 488) (w := v) (s := u1) e ⟨ok,subvalid g.list field⟩
  refine ⟨u2,r0.append (r1),⟨p2,?_,?_,?_,?_,?_⟩,hold.storeKeep,
    bank.writeList g field store⟩
  all_goals
    apply HasWord.storeKeep
    iterate 1 apply HasWord.regKeep _ (by decide)
    first | exact act.sp | exact act.arena | exact act.actions | exact act.reserve | exact act.connection

end Quic.ConnTell.RISCV64
