import Proofs.QuicTPReadRISCV64CIDArgSites
import Proofs.QuicTPReadCIDSpill

noncomputable section
namespace Quic.TPRead.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.TPRead.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 700000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.Vget (relativeAddress)
open Quic.Put24.Contract (Profile)
variable {t : RAMMachine}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}

variable {k : Identity}

structure CIDArgs (l : Load .linuxRV) (a : Invocation) (s : RAMMachine) (k : Identity)
    (cur last : Address) (wire v : Wire) (q : Pending) : Prop where
  loop : LoopAt l a s (cidOffset k) cur wire q
  ptr : HasWord s 10 (a.b.slot .linuxRV)
  sizePtr : HasWord s 11 (cell .linuxRV a.b (countOffset .linuxRV))
  record : HasWord s 12 (Quic.Equal.address a.b.connection k.offset)
  output : HasWord s 13 (cell .linuxRV a.b (resultOffset .linuxRV))
  finish : HasWord s 24 last
  count : wordAt (bytes a s) (cell .linuxRV a.b (countOffset .linuxRV)) = BitVec.ofNat 64 v.length
  data : Stores (fun v => mappedBytes (mapping a s) v 1) (a.b.slot .linuxRV) v

def cidArgsLog (k : Identity) (b : Buffers) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 (passSite k + 0),fetchWidth (address b.entry (passSite k + 0)) (passSite k + 0),[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (passSite k + 2),fetchWidth (address b.entry (passSite k + 2)) (passSite k + 2),[(.write,cell .linuxRV b 160,8)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (passSite k + 4),fetchWidth (address b.entry (passSite k + 4)) (passSite k + 4),[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (passSite k + 6),fetchWidth (address b.entry (passSite k + 6)) (passSite k + 6),[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (passSite k + 10),fetchWidth (address b.entry (passSite k + 10)) (passSite k + 10),[]⟩]

theorem cidArgsScope (k : Identity) (e : Loaded l a) : Scoped .linuxRV a.b (cidArgsLog k a.b) := by
  have g := e.geometry
  have top : passSite k ≤ 844 := by cases k <;> decide
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := passSite k + 0)
    (by change passSite k + 0 + _ ≤ 1088;have := (fw (passSite k + 0)).2;omega)
    (fw (passSite k + 0)).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := passSite k + 2)
    (by change passSite k + 2 + _ ≤ 1088;have := (fw (passSite k + 2)).2;omega)
    (fw (passSite k + 2)).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 160,8))
      (show writes .linuxRV a.b (cell .linuxRV a.b 160) 8 from
        .inr (g.frameWord (off := 160) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := passSite k + 4)
    (by change passSite k + 4 + _ ≤ 1088;have := (fw (passSite k + 4)).2;omega)
    (fw (passSite k + 4)).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := passSite k + 6)
    (by change passSite k + 6 + _ ≤ 1088;have := (fw (passSite k + 6)).2;omega)
    (fw (passSite k + 6)).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := passSite k + 10)
    (by change passSite k + 10 + _ ≤ 1088;have := (fw (passSite k + 10)).2;omega)
    (fw (passSite k + 10)).1 noAccess) ?_
  exact Scoped.empty

theorem passRegisters (e : Loaded l a) {w : RAMMachine}
    (keep : LoopAt l a w (passSite k+4) cur wire q)
    (ptr : HasWord w 10 (a.b.slot .linuxRV)) (stop : HasWord w 24 last)
    (count : wordAt (bytes a w) (cell .linuxRV a.b 160) = BitVec.ofNat 64 v.length)
    (data : Stores (fun v => mappedBytes (mapping a w) v 1) (a.b.slot .linuxRV) v) :
    ∃ t, Path engine .linuxRV a.b ((cidArgsLog k a.b).drop 2) w t ∧
      CIDArgs l a t k cur last wire v q := by
  have p2 := keep.pc
  obtain ⟨r2,p3⟩ := one_addi e p2 (src := 2) (dst := 11) (argOpSite2 k)
    (argOpDecode2 k w (e.controls _ p2.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ keep.sp 160 rfl
  let y := regStep l.actualEntry (passSite k+4) w 11 (cell .linuxRV a.b 160)
  rw [show instructionWidth (passSite k + 4) = 2 by cases k <;> rfl] at p3
  change At (a := a) l y (passSite k+6) at p3
  have sz : HasWord y 11 (cell .linuxRV a.b 160) := word_set (validReg _ (by decide)) _
  have base : HasWord y 9 a.b.connection := keep.conn.regKeep (by decide)
  obtain ⟨r3,p4⟩ := one_addi e p3 (src := 9) (dst := 12) (argOpSite3 k)
    (argOpDecode3 k y (e.controls _ p3.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ base (BitVec.ofNat 12 k.offset) rfl
  rw [show sign_extend (m := 64) (BitVec.ofNat 12 k.offset) = BitVec.ofNat 64 k.offset by cases k <;> rfl] at r3 p4
  let z := regStep l.actualEntry (passSite k+6) y 12 (Quic.Equal.address a.b.connection k.offset)
  rw [show instructionWidth (passSite k + 6) = 4 by cases k <;> rfl] at p4
  change At (a := a) l z (passSite k+10) at p4
  have recPtr : HasWord z 12 (Quic.Equal.address a.b.connection k.offset) := word_set (validReg _ (by decide)) _
  have top : HasWord z 2 (a.b.fp .linuxRV) := (keep.sp.regKeep (by decide)).regKeep (by decide)
  obtain ⟨r4,p5⟩ := one_addi e p4 (src := 2) (dst := 13) (argOpSite4 k)
    (argOpDecode4 k z (e.controls _ p4.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ top 168 rfl
  let t := regStep l.actualEntry (passSite k+10) z 13 (cell .linuxRV a.b 168)
  rw [show passSite k + 10 + instructionWidth (passSite k + 10) = cidOffset k by cases k <;> rfl] at p5
  have steps := (r2.path.append r3.path).append r4.path
  have log : [observe (address l.actualEntry (passSite k+4)) (passSite k+4) w] ++
      [observe (address l.actualEntry (passSite k+6)) (passSite k+6) y] ++
      [observe (address l.actualEntry (passSite k+10)) (passSite k+10) z] = (cidArgsLog k a.b).drop 2 := by
    rw [cidArgsLog,e.located.entry];cases k <;> rfl
  rw [log] at steps
  have same : bytes a t = bytes a w := bytes_mem_congr rfl
  refine ⟨t,steps,⟨p5,top.regKeep (by decide),?_,?_,?_,?_,?_⟩,
    ?_,?_,recPtr.regKeep (by decide),word_set (validReg _ (by decide)) _,?_,?_,?_⟩
  · iterate 3 apply HasWord.regKeep _ (by decide)
    exact keep.conn
  · iterate 3 apply HasWord.regKeep _ (by decide)
    exact keep.cursor
  · iterate 3 apply HasWord.regKeep _ (by decide)
    exact keep.stop
  · iterate 3 apply HasWord.regKeep _ (by decide)
    exact keep.seen
  · rw [same];exact keep.mem
  · iterate 3 apply HasWord.regKeep _ (by decide)
    exact ptr
  · iterate 2 apply HasWord.regKeep _ (by decide)
    exact sz
  · iterate 3 apply HasWord.regKeep _ (by decide)
    exact stop
  · rw [same];exact count
  · intro i hi
    have eq := data i hi
    dsimp only at eq ⊢
    rw [readByte,same];rw [readByte] at eq
    exact eq

theorem passCID (e : Loaded l a) (c : Children RAMMachine)
    (input : CIDInput l a s k cur last wire v q) (small : v.length ≤ 20) :
    ∃ t, Route engine .linuxRV a.b c ((cidArgsLog k a.b).map Observation.step) s t ∧
      CIDArgs l a t k cur last wire v q := by
  have h := input.atPass
  have g := e.geometry
  obtain ⟨r0,p1⟩ := one_reg e h.pc (n := 7) (argOpSite0 k)
    (argOpDecode0 k s (e.controls _ h.pc.frame).2.1) (validReg _ (by decide)) 0
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister])) rfl
  let u := regStep l.actualEntry (passSite k) s 7 0
  rw [show instructionWidth (passSite k) = 2 by cases k <;> rfl] at p1
  change At (a := a) l u (passSite k+2) at p1
  have sp : HasWord u 2 (a.b.fp .linuxRV) := h.sp.regKeep (by decide)
  have val : HasWord u 23 (BitVec.ofNat 64 v.length) := input.count.regKeep (by decide)
  have ok := wordSlot (a := a) g (d := 160) (by decide) (by decide)
  obtain ⟨r1,p2⟩ := one_store8 e p1 (base := 2) (src := 23) (argOpSite1 k)
    (argOpDecode1 k u (e.controls _ p1.frame).2.1)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 160) sp val 160 rfl rfl ok.1 ok.1.2.1
  rw [show instructionWidth (passSite k + 2) = 2 by cases k <;> rfl] at p2
  let w := storeStep l.actualEntry (passSite k+2) u (a.physical (cell .linuxRV a.b 160))
    8 ((BitVec.ofNat 64 v.length).setWidth (8*8))
  change At (a := a) l w (passSite k+4) at p2
  have store : bytes a w = written (bytes a s) (cell .linuxRV a.b 160) (BitVec.ofNat 64 v.length) := by
    have eq : bytes a u = bytes a s := bytes_mem_congr rfl
    rw [← eq]
    exact slot_store e ok
  obtain ⟨mem,count⟩ := h.mem.spill g (d := 160) (by decide) (by decide)
    (by intro i hi;simp [saved] at hi;omega) store
  have data : Stores (fun v => mappedBytes (mapping a w) v 1) (a.b.slot .linuxRV) v :=
    cidSpill g (d := 160) (by decide) (by decide) small input.data (readByte a s) (readByte a w) store
  have keep : LoopAt l a w (passSite k+4) cur wire q :=
    ⟨p2,sp.storeKeep,(h.conn.regKeep (by decide)).storeKeep,(h.cursor.regKeep (by decide)).storeKeep,
      (h.stop.regKeep (by decide)).storeKeep,(h.seen.regKeep (by decide)).storeKeep,mem⟩
  have ptr : HasWord w 10 (a.b.slot .linuxRV) := (input.slot.regKeep (by decide)).storeKeep
  have stop : HasWord w 24 last := (input.finish.regKeep (by decide)).storeKeep
  have joined := r0.path.append r1.path
  have log : [observe (address l.actualEntry (passSite k)) (passSite k) s] ++
      [observe (address l.actualEntry (passSite k+2)) (passSite k+2) u] = (cidArgsLog k a.b).take 2 := by
    rw [← e.located.entry]
    have sp' := reg2 sp
    cases k <;> simp [observe,cidArgsLog,passSite,cidByteOffset,cell,sp',address]
  rw [log] at joined
  obtain ⟨t,rest,args⟩ := passRegisters e keep ptr stop count data
  have steps := joined.append rest
  rw [List.take_append_drop] at steps
  exact ⟨t,.block steps (cidArgsScope k e),args⟩

end Quic.TPRead.RISCV64
