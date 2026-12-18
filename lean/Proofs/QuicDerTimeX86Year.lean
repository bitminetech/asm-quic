import Proofs.QuicDerTimeFormat
import Proofs.QuicDerTimeX86Tests

namespace Quic.DerTime.X86_64

open X86
open Quic.Baseline Quic.DerTime.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

structure SizedYear (a : Invocation os) (s : Cpu) (n : Nat) : Prop where
  testing : Testing a s 85
  width : s.regs.rbp = BitVec.ofNat 64 n

def set2Log (b : Buffers) : List Event :=
  [⟨b.entry + 80,5,[]⟩]

theorem set2 (e : Loaded load a) (c : Testing a s 80) :
    ∃ t, Runs a (set2Log a.b) s t ∧ SizedYear a t 2 := by
  have p := c.active.atPC
  let u24 := opbd02000000 s
  have r23 := site23 e p
  have p24 : At a u24 85 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 5 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  simp only [observe,p.pc,p24.pc,List.cons_append,List.nil_append] at r23
  refine ⟨_,r23,⟨⟨⟨?_,p24.live,p24.frame⟩,c.active.stack,c.active.bank,c.active.ambient⟩,c.pos,c.tag,c.len⟩,rfl⟩
  exact p24.pc

def set4Log (b : Buffers) : List Event :=
  [⟨b.entry + 63,5,[]⟩,
   ⟨b.entry + 68,2,[]⟩]

theorem set4 (e : Loaded load a) (c : Testing a s 63) :
    ∃ t, Runs a (set4Log a.b) s t ∧ SizedYear a t 4 := by
  have p := c.active.atPC
  let u20 := opbd04000000 s
  have r19 := site19 e p
  have p20 : At a u20 68 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 5 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have q := site20 e p20 (by
    rw [p20.pc,BitVec.add_assoc,BitVec.add_assoc]
    exact canonicalSite e 85 (by decide))
  have path := r19.append q
  simp only [observe,p.pc,p20.pc,List.cons_append,List.nil_append] at path
  refine ⟨_,path,⟨⟨⟨?_,p20.live,p20.frame⟩,c.active.stack,c.active.bank,c.active.ambient⟩,c.pos,c.tag,c.len⟩,rfl⟩
  change u20.rip + 2 + 15 = _
  rw [p20.pc,BitVec.add_assoc,BitVec.add_assoc];rfl

def formatLog (b : Buffers) (x : Input) : List Event :=
  test23Log b ++ (if x.tag = 23 then
    test13Log b ++ (if x.content.length = 13 then set2Log b else [])
  else test24Log b ++ (if x.tag = 24 then
    test15Log b ++ (if x.content.length = 15 then set4Log b else [])
  else []))

theorem chooseYear (e : Loaded load a) (c : Header a s) :
    ∃ t, Runs a (formatLog a.b a.input) s t ∧
      (if fitsFormat a.input then SizedYear a t (yearSize a.input) else Live a t 523) := by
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

end Quic.DerTime.X86_64
