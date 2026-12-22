import Proofs.QuicDeriveKeysX86Grants
namespace Quic.DeriveKeys.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.DeriveKeys.Registered
open Quic.MessageHash (offset)
open Quic.HkdfExtract (atByte within)
open Quic.ExpandLabel.X86_64 (OS)
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {base : Val} {s t u v : Cpu} {a : Val} {os : OS} {k : Part} {done : List UInt8}

theorem preserved (e : Entry base s) (h : saved s t)
    (same : ∀ a, ¬within (bottom s) 1432 a → ¬within s.regs.rsi 48 a →
      u.mem.read a = t.mem.read a) : saved s u := by
  have atSlot (n : Nat) (fit : n ≤ 6) :
      u.mem.readSize .q (spillAddress s n) = t.mem.readSize .q (spillAddress s n) := by
    apply read_word_unchanged
    intro j hj
    have loc := slotByte e (n:=n) (by omega) hj
    have room := e.stackLower
    apply same
    · unfold within
      rw [bottomNat e]
      omega
    · intro bad
      apply e.inputs.output.apart _ bad
      unfold within
      rw [bottomNat e]
      omega
  refine ⟨fun i hi => (atSlot _ hi).trans (h.1 i hi),?_⟩
  have eq := atSlot 0 (by decide)
  rw [show spillAddress s 0 = s.regs.rsp from BitVec.sub_zero _] at eq
  exact eq.trans h.2

theorem Ready.finish (r : Ready base s t k done) (e : Entry base s)
    (atPos : done.length = k.start)
    {log} (h : Quic.ExpandLabel.X86_64.RunTo os (expandPC base) t u log) :
    Returned base s u k (next base s done k) := by
  obtain ⟨x,y,_,_,_,exit,_⟩ := h
  obtain ⟨sp,pc,live,regs,df,ret,post⟩ := exit
  rw [r.addr,r.len] at ret
  rw [r.low,r.params] at post
  have src : u.regs.rbx = t.regs.rbx := congrArg Prod.fst regs
  have dst : u.regs.rbp = t.regs.rbp := congrArg (fun x => x.2.1) regs
  refine ⟨⟨live,df,preserved e r.stack ?_,
    r.progress.expand e.inputs e.labels (by decide) k atPos post⟩,
    ⟨src.trans r.src,dst.trans r.dst⟩,pc.trans r.ret,?_,ret⟩
  · intro a stack far
    apply post.2 _ stack
    change ¬within (atByte s.regs.rsi k.start) (BitVec.ofNat 64 k.length).toNat a
    rw [show (BitVec.ofNat 64 k.length).toNat = k.length by cases k <;> decide]
    exact fun d => far (outputPart e d)
  · rw [sp,r.sp]
    change s.regs.rsp - 96 + 8 = _
    bv_omega

theorem pair {x y : Cpu} {other} (e : Entry base s) (f : Entry base x)
    (g : Grants os base s) (j : Grants os base x) (pub : Public s x)
    (r : Ready base s t k done) (q : Ready base x y k other)
    (a : done.length = k.start) (b : other.length = k.start) :
    ∃ log u v, Call os base t u log ∧ Call os base y v log ∧
      Returned base s u k (next base s done k) ∧ Returned base x v k (next base x other k) := by
  have l := r.entry e g a
  have m := q.entry f j b
  obtain ⟨log,⟨w,z,u,left⟩,⟨m₁,n,v,right⟩⟩ := Quic.ExpandLabel.X86_64.equal os (expandPC base) t y l m (r.visible q pub)
  have i : Quic.ExpandLabel.X86_64.RunTo os (expandPC base) t u log := ⟨w,z,left⟩
  have p : Quic.ExpandLabel.X86_64.RunTo os (expandPC base) y v log := ⟨m₁,n,right⟩
  exact ⟨log,u,v,⟨l,i⟩,⟨m,p⟩,r.finish e a i,q.finish f b p⟩

end Quic.DeriveKeys.X86_64
