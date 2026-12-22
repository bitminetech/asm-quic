import Proofs.QuicHandshakeKeysX86Children
import Proofs.QuicHkdfExtractX86Equal
namespace Quic.HandshakeKeys.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.HandshakeKeys.Registered
open Quic.MessageHash (offset)
open Quic.HkdfExtract (atByte within)
open Quic.ExpandLabel.X86_64 (OS)
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {link : LinkProfile} {base : Val} {s t u v : Cpu} {a : Val} {os : OS}

variable {x y : Cpu} {d : Side} {ra : Nat}

structure ReadyExpand (base : Val) (s t : Cpu) (ra : Nat) : Prop extends Prepared base s t ra where
  pc : t.rip = expandPC base
  args : Quic.ExpandLabel.X86_64.pointers t = expandArgs (pointers base s)

theorem ReadyExpand.entry (r : ReadyExpand base s t ra) (e : Entry base s) (g : Grants os link base s) :
    Quic.ExpandLabel.X86_64.Entry os (expandPC base) t := by
  have h := g.expand t r.available r.args
  obtain ⟨lo,hi,_⟩ := r.stackBounds e (n:=1432) (by decide)
  refine ⟨r.pc,r.live,r.df,h.codeEnd,h.code,h.codeSeparate,h.codeValid,r.valid e,lo,hi,h.area,?_,
    h.secretValid,h.labelValid,h.contextValid,h.dstValid,h.copyEnd,
    h.copyLoaded,h.copySeparate,h.bodiesFree,h.shaFree,h.crypto⟩
  rw [Quic.ExpandLabel.X86_64.bottom,r.sp,r.args]
  have c := smaller e (n:=1432) (by decide)
  exact e.inputs.expand c

def AfterExpand (base : Val) (s t u : Cpu) (ra : Nat) :=
  Resumed base s u ra ∧
    Quic.ExpandLabel.Post (low s 1432) 1432 (expandArgs (pointers base s)) t.mem.read u.mem.read

theorem ReadyExpand.finish (r : ReadyExpand base s t ra) (e : Entry base s) {log}
    (run : Quic.ExpandLabel.X86_64.RunTo os (expandPC base) t u log) : AfterExpand base s t u ra := by
  obtain ⟨_,_,_,_,_,⟨sp,pc,live,regs,df,ret,post⟩,_⟩ := run
  rw [Quic.ExpandLabel.X86_64.bottom,r.sp,r.args] at post
  refine ⟨r.resume e live pc sp regs df ?_,post⟩
  intro a far w
  apply post.2
  · have z := highAway e (n:=1432) (by decide) far
    change ¬within (low s 1432) 1432 a
    unfold within at *
    omega
  · exact fun x => w (.inr x)

theorem expandPair (e : Entry base s) (f : Entry base x)
    (g : Grants os link base s) (j : Grants os link base x) (pub : Public s x)
    (r : ReadyExpand base s t ra) (q : ReadyExpand base x y ra) :
    ∃ log u v, Expand os base t u log ∧ Expand os base y v log ∧
      AfterExpand base s t u ra ∧ AfterExpand base x y v ra := by
  have l := r.entry e g
  have m := q.entry f j
  have ⟨sp,ret⟩ := r.public q.toPrepared pub
  have same : Quic.ExpandLabel.X86_64.Public t y :=
    ⟨sp,by rw [r.args,q.args,samePointers pub],ret⟩
  obtain ⟨log,u,v,w,z⟩ := Quic.DeriveSecret.X86_64.pair os (expandPC base) t y l m same
  exact ⟨log,u,v,⟨l,w⟩,⟨m,z⟩,r.finish e w,q.finish f z⟩

end Quic.HandshakeKeys.X86_64
