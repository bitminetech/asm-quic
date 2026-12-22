import Proofs.QuicFinishedMacX86Setup
import Proofs.QuicDeriveSecretX86Exit
import Expected.QuicFinishedMacX86Resources

namespace Quic.FinishedMac.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.FinishedMac.Registered
open Quic.HkdfExtract (atByte within Delta inside plus Header)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {w : Bool} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}

variable {link : LinkProfile}

theorem Launch.low (h : Launch base s t) : Quic.ExpandLabel.X86_64.bottom t = bottom s := by
  rw [Quic.ExpandLabel.X86_64.bottom,h.sp]
  exact BitVec.add_sub_cancel _ _

theorem Launch.visible {x y : Cpu} (h : Launch base s t) (g : Launch base x y) (p : Public s x) :
    Quic.ExpandLabel.X86_64.Public t y := by
  unfold Quic.ExpandLabel.X86_64.Public
  rw [h.sp,g.sp,h.args,g.args,h.link,g.link]
  simp only [spot,expandArgs,pointers,bottom,p.1,p.2.1,and_self]

theorem narrow {x : Val} (h : Quic.ExpandLabel.Span (bottom s) 1824 x n) :
    Quic.ExpandLabel.Span (bottom s) 1440 x n :=
  ⟨h.bound,fun p hit bad => h.apart p hit ⟨bad.1,by have := bad.2; omega⟩⟩

theorem Launch.entry (h : Launch base s t) (e : Entry os base s) (r : Resources os link base s) :
    Quic.ExpandLabel.X86_64.Entry os (expandPC base) t := by
  have g := r.expand t h.sp h.args (fun _ => h.fixed.same e)
  refine ⟨h.pc,h.live,h.forward,g.codeEnd,g.code,g.codeSeparate,g.codeValid,?_,?_,?_,g.area,?_,
    g.secretValid,g.labelValid,g.contextValid,g.dstValid,g.copyEnd,g.copyLoaded,g.copySeparate,
    g.bodiesFree,g.shaFree,g.crypto⟩
  · rw [h.link]
    exact e.codeValid 110 (by decide)
  · rw [h.sp,spot,e.stack.index (by decide)]
    omega
  · rw [h.sp]
    exact e.stack.segment (by decide) (by decide)
  · rw [h.low,h.args]
    refine ⟨show 8 ≤ 32 by decide,show 0 ≤ 32 by decide,show 32 ≤ 64 by decide,narrow e.buffers.secret,narrow e.buffers.literal,
      ⟨show 0+0 ≤ 2^64 by decide,?_⟩,⟨e.stack.segment (i:=1496) (j:=32) (by decide) (by decide),?_⟩⟩
    · intro a h
      change within 0 0 a at h
      unfold within at h
      omega
    · intro a h
      change within (spot s 1496) 32 a at h
      rw [within,spot,e.stack.index (by decide)] at h
      unfold within
      omega

structure Derived (base : Val) (s t : Cpu) : Prop extends At base s t 110 where
  headers : Headers s t.mem
  result : Expanded (bottom s) 1824 (pointers base s) (count s) s.mem.read t.mem.read

theorem Launch.done (h : Launch base s t) (e : Entry os base s) {log}
    (run : Quic.ExpandLabel.X86_64.RunTo os (expandPC base) t u log) :
    Derived base s u := by
  obtain ⟨_,_,_,_,_,⟨sp,pc,live,nv,df,_,post⟩,_⟩ := run
  rw [h.low,h.args] at post
  have result := expanded e.buffers e.literal (fun _ => h.fixed.same e) (by decide) post (count s)
  have fixed : Fixed s u.mem := by
    intro a away
    apply Eq.trans (post.2 a ?_ ?_) (h.fixed a away)
    all_goals rw [show atByte (bottom s) 0 = bottom s from BitVec.add_zero _] at away
    · unfold within at away ⊢
      omega
    · change ¬within (spot s 1496) 32 a
      rw [within,spot,e.stack.index (by decide)]
      unfold within at away
      omega
  have keep {k : Nat} (hk : k = 1472 ∨ k = 1528) (hd : Header (t.mem.readSize .q) (spot s k)) :
      Header (u.mem.readSize .q) (spot s k) := by
    apply hd.keep
    intro q hq
    apply read_word_unchanged
    intro j hj
    change u.mem.read (atByte (atByte (spot s k) (8*q)) j) = t.mem.read (atByte (atByte (spot s k) (8*q)) j)
    unfold spot
    rw [plus,plus]
    apply post.2
    · rw [within,e.stack.index (by omega)]
      omega
    · change ¬within (spot s 1496) 32 _
      rw [within,spot,e.stack.index (by decide),e.stack.index (by omega)]
      omega
  refine ⟨⟨pc.trans h.link,live,df,?_,(congrArg (fun v => v.2.2.1) nv).trans h.secret,
    (congrArg (fun v => v.2.2.2.1) nv).trans h.dst,(congrArg (fun v => v.2.1) nv).trans h.tls,
    fixed⟩,⟨keep (.inl rfl) h.headers.salt,keep (.inr rfl) h.headers.ikm⟩,result⟩
  rw [sp,h.sp]
  exact plus _ 1432 8

end Quic.FinishedMac.X86_64
