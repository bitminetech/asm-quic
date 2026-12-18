import Proofs.QuicDerTimeFormat
import Proofs.QuicDerTimeARM64Tests

namespace Quic.DerTime.ARM64

open Arm64
open Quic.Baseline Quic.DerTime.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

structure SizedYear (a : Invocation os) (s : State) (n : Nat) : Prop where
  testing : Testing a s 92
  width : reg s 20 = BitVec.ofNat 64 n

def set2Log (b : Buffers) : List Event :=
  [⟨b.entry + 88,4,[]⟩]

theorem set2 (e : Loaded load a) (c : Testing a s 88) :
    ∃ t, Runs a (set2Log a.b) s t ∧ SizedYear a t 2 := by
  have p := c.active.atPC
  let u23 := opd2800054 s
  have r22 := site22 e p
  have p23 : At a u23 92 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  refine ⟨_,r22,⟨⟨⟨?_,p23.live,p23.frame⟩,c.active.stack,c.active.bank,c.active.out,c.active.vector,c.active.thread,c.active.fpsr,c.active.reserved⟩,c.pos,c.tag,c.len⟩,rfl⟩
  exact p23.pc

def set4Log (b : Buffers) : List Event :=
  [⟨b.entry + 72,4,[]⟩,
   ⟨b.entry + 76,4,[]⟩]

theorem set4 (e : Loaded load a) (c : Testing a s 72) :
    ∃ t, Runs a (set4Log a.b) s t ∧ SizedYear a t 4 := by
  have p := c.active.atPC
  let u19 := opd2800094 s
  have r18 := site18 e p
  have p19 : At a u19 76 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have q := site19 e p19
  have path := r18.append q
  refine ⟨_,path,⟨⟨⟨?_,p19.live,p19.frame⟩,c.active.stack,c.active.bank,c.active.out,c.active.vector,c.active.thread,c.active.fpsr,c.active.reserved⟩,c.pos,c.tag,c.len⟩,rfl⟩
  change u19.pc + 16 = _
  rw [p19.pc,BitVec.add_assoc];rfl

def formatLog (b : Buffers) (x : Input) : List Event :=
  test23Log b ++ (if x.tag = 23 then
    test13Log b ++ (if x.content.length = 13 then set2Log b else [])
  else test24Log b ++ (if x.tag = 24 then
    test15Log b ++ (if x.content.length = 15 then set4Log b else [])
  else []))

theorem chooseYear (e : Loaded load a) (c : Header a s) :
    ∃ t, Runs a (formatLog a.b a.input) s t ∧
      (if fitsFormat a.input then SizedYear a t (yearSize a.input) else Live a t 536) := by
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

end Quic.DerTime.ARM64
