import Proofs.QuicDerTimeFormat
import Proofs.QuicDerTimeRISCV64Tests

noncomputable section
namespace Quic.DerTime.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.DerTime.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

structure SizedYear (a : Invocation) (s : RAMMachine) (n : Nat) : Prop where
  testing : Testing a s 80
  width : HasWord s 18 (BitVec.ofNat 64 n)

def set2Log (b : Buffers) : List Event :=
  [⟨b.entry + 78,2,[]⟩]

theorem set2 (e : Loaded load a) (c : Testing a s 78) :
    ∃ t, Runs a (set2Log a.b) s t ∧ SizedYear a t 2 := by
  have p : At (a := a) load s 78 :=
    ⟨by rw [←e.link.current];exact c.active.pc,c.active.frame.1⟩
  obtain ⟨r,m⟩ := one_addi e p (by decide) (src := 0) (dst := 18)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall]) 0 rfl 2 rfl
  let u := regStep load.actualEntry 78 s 18 2
  change At (a := a) load u 80 at m
  have w : HasWord u 18 (BitVec.ofNat 64 2) := word_set (validReg _ (by decide)) _
  have path := r
  have f := m
  simp only [observe,e.width,List.cons_append,List.nil_append] at path
  refine ⟨u,?_,⟨⟨?_,c.active.frame.mem f.frame rfl,?_,c.active.bank,?_⟩,?_,?_,?_⟩,?_⟩
  · unfold set2Log
    rw [e.link.current];exact path
  · rw [e.link.current];exact f.pc
  · exact c.active.stack.regKeep (by decide)
  · exact c.active.out.regKeep (by decide)
  · exact c.pos.regKeep (by decide)
  · exact c.tag.regKeep (by decide)
  · exact c.len.regKeep (by decide)
  · exact w

def set4Log (b : Buffers) : List Event :=
  [⟨b.entry + 68,4,[]⟩,
   ⟨b.entry + 70,2,[]⟩]

theorem set4 (e : Loaded load a) (c : Testing a s 68) :
    ∃ t, Runs a (set4Log a.b) s t ∧ SizedYear a t 4 := by
  have p : At (a := a) load s 68 :=
    ⟨by rw [←e.link.current];exact c.active.pc,c.active.frame.1⟩
  obtain ⟨r,m⟩ := one_addi e p (by decide) (src := 0) (dst := 18)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall]) 0 rfl 4 rfl
  let u := regStep load.actualEntry 68 s 18 4
  change At (a := a) load u 70 at m
  have w : HasWord u 18 (BitVec.ofNat 64 4) := word_set (validReg _ (by decide)) _
  obtain ⟨q,f⟩ := one_jal e m (dest := 80) (by decide) 10 rfl (pc_relative _ _ rfl) (by decide)
  have path := r.append q
  simp only [observe,e.width,List.cons_append,List.nil_append] at path
  refine ⟨jumpStep load.actualEntry 70 u (address load.actualEntry 80),?_,⟨⟨?_,c.active.frame.mem f.frame rfl,?_,c.active.bank,?_⟩,?_,?_,?_⟩,?_⟩
  · unfold set4Log
    rw [e.link.current];exact path
  · rw [e.link.current];exact f.pc
  · exact jump_keeps (c.active.stack.regKeep (by decide)) (by decide) (by decide)
  · exact jump_keeps (c.active.out.regKeep (by decide)) (by decide) (by decide)
  · exact jump_keeps (c.pos.regKeep (by decide)) (by decide) (by decide)
  · exact jump_keeps (c.tag.regKeep (by decide)) (by decide) (by decide)
  · exact jump_keeps (c.len.regKeep (by decide)) (by decide) (by decide)
  · exact jump_keeps (w) (by decide) (by decide)

def formatLog (b : Buffers) (x : Input) : List Event :=
  test23Log b ++ (if x.tag = 23 then
    test13Log b ++ (if x.content.length = 13 then set2Log b else [])
  else test24Log b ++ (if x.tag = 24 then
    test15Log b ++ (if x.content.length = 15 then set4Log b else [])
  else []))

theorem chooseYear (e : Loaded load a) (c : Header a s) :
    ∃ t, Runs a (formatLog a.b a.input) s t ∧
      (if fitsFormat a.input then SizedYear a t (yearSize a.input) else Live a t 440) := by
  obtain ⟨u,r,p⟩ := test23 e ⟨c.active,c.pos,c.tag,c.len⟩
  unfold formatLog fitsFormat yearSize
  by_cases tag : a.input.tag = 23
  · rw [if_pos tag] at p
    simp only [if_pos tag,decide_eq_true_eq]
    obtain ⟨v,q,m⟩ := test13 e p
    by_cases size : a.input.content.length = 13
    · rw [if_neg (show ¬ a.input.content.length ≠ 13 from fun f => f size)] at m
      obtain ⟨t,k,y⟩ := set2 e m
      simp only [if_pos size]
      exact ⟨t,r.append (q.append k),y⟩
    · rw [if_pos size] at m
      simp only [if_neg size,List.append_nil]
      exact ⟨v,r.append q,m.active⟩
  · rw [if_neg tag] at p
    obtain ⟨v,q,m⟩ := test24 e p
    by_cases alt : a.input.tag = 24
    · rw [if_neg (show ¬ a.input.tag ≠ 24 from fun f => f alt)] at m
      obtain ⟨w,k,f⟩ := test15 e m
      simp only [if_neg tag,if_pos alt,decide_eq_true_eq]
      by_cases size : a.input.content.length = 15
      · rw [if_neg (show ¬ a.input.content.length ≠ 15 from fun f => f size)] at f
        obtain ⟨t,d,y⟩ := set4 e f
        simp only [if_pos size]
        exact ⟨t,r.append (q.append (k.append d)),y⟩
      · rw [if_pos size] at f
        simp only [if_neg size,List.append_nil]
        exact ⟨w,r.append (q.append k),f.active⟩
    · rw [if_pos alt] at m
      simp only [if_neg tag,if_neg alt,Bool.false_eq_true,if_false,List.append_nil]
      exact ⟨v,r.append q,m.active⟩

end Quic.DerTime.RISCV64
