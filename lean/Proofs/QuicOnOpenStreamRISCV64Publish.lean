import Proofs.QuicOnOpenStreamRISCV64ActionExit
import Proofs.QuicOnOpenStreamTail

noncomputable section
namespace Quic.OnOpenStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnOpenStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

set_option maxHeartbeats 790000

def publishLog (p : Buffers) (x : Input) : List Event :=
  [⟨p.entry + 114, 2, [(.read,localAt p 144,8)]⟩,
   ⟨p.entry + 116, 4, []⟩,
   ⟨p.entry + 118, 4, [(.read,p.event+16,8)]⟩,
   ⟨p.entry + 122, 4, [(.write,recordBase p x+24,8)]⟩,
   ⟨p.entry + 126, 4, [(.read,p.event+24,8)]⟩,
   ⟨p.entry + 130, 4, [(.write,recordBase p x+32,8)]⟩]

theorem publish_scope (e : Loaded load a) (room : 24+a.x.count+40 ≤ a.x.capacity) :
    Scoped .linuxRV a.b (publishLog a.b a.x) := by
  have size : (a.b.code .linuxRV).size = 160 := by rfl
  have cell := (temp_position e (d := 144) (by decide) (by decide)).1
  obtain ⟨h1,a1⟩ := eventCell e.geometry 16 (by decide) (by decide)
  obtain ⟨h2,a2⟩ := eventCell e.geometry 24 (by decide) (by decide)
  obtain ⟨out1,b1,_⟩ := recordCell e.geometry e.input room 24 (by decide) (by decide)
  obtain ⟨out2,b2,_⟩ := recordCell e.geometry e.input room 32 (by decide) (by decide)
  refine Scoped.cons (e.geometry.observed (d := 114) (w := 2) (by rw [size];decide) (by decide) (singleAccess (.inr (.inr cell.read)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 116) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 118) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inl h1))) ?_
  refine Scoped.cons (e.geometry.observed (d := 122) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inl out1))) ?_
  refine Scoped.cons (e.geometry.observed (d := 126) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inl h2))) ?_
  refine Scoped.cons (e.geometry.observed (d := 130) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inl out2))) ?_
  exact Scoped.empty

theorem reg6 {v : Address} (h : HasWord s 6 v) : reg s .x6 = v := by
  change s.regs.get? .x6 = some v at h
  simp [reg,h]

theorem reg21 {v : Address} (h : HasWord s 21 v) : reg s .x21 = v := by
  change s.regs.get? .x21 = some v at h
  simp [reg,h]

theorem publish (e : Loaded load a) (no : a.x.opened = none) (k : Publish a s) :
    ∃ t, Runs a (publishLog a.b a.x) s t ∧ Finishing a t := by
  have c := k.held
  have room := k.room
  have cell := (temp_position e (d := 144) (by decide) (by decide)).1
  obtain ⟨h1,a1⟩ := eventCell e.geometry 16 (by decide) (by decide)
  obtain ⟨h2,a2⟩ := eventCell e.geometry 24 (by decide) (by decide)
  obtain ⟨out1,b1,_⟩ := recordCell e.geometry e.input room 24 (by decide) (by decide)
  obtain ⟨out2,b2,_⟩ := recordCell e.geometry e.input room 32 (by decide) (by decide)
  have fit0 : (frameBase a.b+144).toNat+8 ≤ 2^64 := cell.fit
  have fit1 : (a.b.event+16).toNat+8 ≤ 2^64 := subvalid e.geometry.event h1
  have fit2 : (a.b.event+24).toNat+8 ≤ 2^64 := subvalid e.geometry.event h2
  have out := k.data.output room
  have loc : a.b.output .linuxRV = frameBase a.b + 144 := by
    unfold Buffers.output Buffers.appendArg;rw [BitVec.add_assoc];rfl
  rw [loc] at out
  have p47 := c.atPC e (off := 114) k.pc
  have r47 := one_load8 e p47 (by decide) (src := 2) (dst := 6)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ c.sp 144 rfl (frameBase a.b + 144) rfl
    ⟨.inr rfl,cell.aligned,.inr (.inr (.inr cell.read))⟩ (.inl (by simp [xreg,duringCall,StreamNew.RISCV64.volatileReg,ScratchRegister]))
  dsimp only at r47
  rw [mappedWord (a := a) (s := s) fit0 rfl,out] at r47
  let u48 := regStep load.actualEntry 114 s 6 (BitVec.ofNat 64 (24+a.x.count))
  have p48 : At (a := a) load u48 116 := r47.2
  have off : HasWord u48 6 (BitVec.ofNat 64 (24+a.x.count)) := word_set (validReg _ (by decide)) _
  have r48 := one_add e p48 (by decide) (lhs := 6) (rhs := 19) (dst := 6)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,StreamNew.RISCV64.volatileReg,ScratchRegister]) _ _ off (c.actions.regKeep (by decide)) rfl
  dsimp only at r48
  have addr : BitVec.ofNat 64 (24+a.x.count) + (buffers a).actions = recordBase a.b a.x :=
    BitVec.add_comm _ _
  rw [addr] at r48
  let u49 := regStep load.actualEntry 116 u48 6 (recordBase a.b a.x)
  have p49 : At (a := a) load u49 118 := r48.2
  have base : HasWord u49 6 (recordBase a.b a.x) := word_set (validReg _ (by decide)) _
  have ev1 : HasWord u49 21 a.b.event := ((c.event.regKeep (by decide)).regKeep (by decide))
  have read1 : wordAt (bytes a u49) (a.b.event+16) = a.x.handle :=
    k.data.eventWord e.geometry (n := bytes a s) (fun _ _ => rfl) 16 (by decide)
  have r49 := one_load8 e p49 (by decide) (src := 21) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ ev1 16 rfl (a.b.event+16) rfl
    ⟨.inr rfl,a1,.inl h1⟩ (.inl (by simp [xreg,duringCall,StreamNew.RISCV64.volatileReg,ScratchRegister]))
  dsimp only at r49
  rw [mappedWord (a := a) (s := u49) fit1 rfl,read1] at r49
  let u50 := regStep load.actualEntry 118 u49 5 a.x.handle
  have p50 : At (a := a) load u50 122 := r49.2
  have data1 : HasWord u50 5 a.x.handle := word_set (validReg _ (by decide)) _
  have base1 : HasWord u50 6 (recordBase a.b a.x) := base.regKeep (by decide)
  have ok1 : canWrite a.b (recordBase a.b a.x+24) 8 :=
    ⟨.inr rfl,b1,.inr (.inl out1)⟩
  have r50 := one_store8 e p50 (by decide) (base := 6) (src := 5)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ _ base1 data1 24 rfl rfl ok1 b1
  let u51 := storeStep load.actualEntry 122 u50 (a.physical (recordBase a.b a.x+24)) 8 a.x.handle
  have p51 : At (a := a) load u51 126 := r50.2
  obtain ⟨f1,m1⟩ := store_at e (c.frame.mem p50.frame rfl) p51.frame ok1
    (t := u51) (w := a.x.handle) (off := 122) rfl
  have ev2 : HasWord u51 21 a.b.event := (ev1.regKeep (by decide)).storeKeep
  have read2 : wordAt (bytes a u51) (a.b.event+24) = (BitVec.ofNat 64 a.x.tag) :=
    k.data.eventWord e.geometry (list_store out1 m1) 24 (by decide)
  have r51 := one_load8 e p51 (by decide) (src := 21) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ ev2 24 rfl (a.b.event+24) rfl
    ⟨.inr rfl,a2,.inl h2⟩ (.inl (by simp [xreg,duringCall,StreamNew.RISCV64.volatileReg,ScratchRegister]))
  dsimp only at r51
  rw [mappedWord (a := a) (s := u51) fit2 rfl,read2] at r51
  let u52 := regStep load.actualEntry 126 u51 5 (BitVec.ofNat 64 a.x.tag)
  have p52 : At (a := a) load u52 130 := r51.2
  have data2 : HasWord u52 5 (BitVec.ofNat 64 a.x.tag) := word_set (validReg _ (by decide)) _
  have base2 : HasWord u52 6 (recordBase a.b a.x) := base1.storeKeep.regKeep (by decide)
  have ok2 : canWrite a.b (recordBase a.b a.x+32) 8 :=
    ⟨.inr rfl,b2,.inr (.inl out2)⟩
  have r52 := one_store8 e p52 (by decide) (base := 6) (src := 5)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ _ base2 data2 32 rfl rfl ok2 b2
  let u53 := storeStep load.actualEntry 130 u52 (a.physical (recordBase a.b a.x+32)) 8 (BitVec.ofNat 64 a.x.tag)
  have p53 : At (a := a) load u53 134 := r52.2
  obtain ⟨f2,m2⟩ := store_at e (f1.mem p52.frame rfl) p53.frame ok2
    (t := u53) (w := (BitVec.ofNat 64 a.x.tag)) (off := 130) rfl
  have pair := m2.trans (congrArg (fun b => written b (recordBase a.b a.x+32)
    (BitVec.ofNat 64 a.x.tag)) m1)
  obtain ⟨keep,status,state,actions⟩ := published k.data e.geometry e.input no room pair
  have spill : Spill (saveBase a.b) (saved a) (bytes a u53) := by
    intro i hi
    exact (keep.stack e.geometry (save_cell e i hi)).trans (c.spill i hi)
  refine ⟨u53,?_,⟨f2,fun _ _ => rfl,spill,
    ((((c.sp.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).storeKeep.regKeep (by decide)).storeKeep,((((c.state.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).storeKeep.regKeep (by decide)).storeKeep,((((c.actions.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).storeKeep.regKeep (by decide)).storeKeep,((((c.event.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).storeKeep.regKeep (by decide)).storeKeep⟩,
    by rw [e.entry];exact p53.pc,by rw [status];exact ((((k.value.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).storeKeep.regKeep (by decide)).storeKeep,state,actions⟩
  have run := (((((r47.1.append r48.1).append r49.1).append r50.1).append r51.1).append r52.1)
  simp only [observe,e.width,List.cons_append,List.nil_append,reg2 c.sp,reg21 ev1,reg21 ev2,
    reg6 base1,reg6 base2] at run
  rw [publishLog,e.entry]
  exact run

end Quic.OnOpenStream.RISCV64
