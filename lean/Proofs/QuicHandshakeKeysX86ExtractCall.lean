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

def extractArgs (last : Bool) (p : Args) :=
  if last then finalArgs p else HandshakeKeys.initial p

variable {last : Bool}

structure ReadyExtract (base : Val) (s t : Cpu) (last : Bool) (ra : Nat) : Prop extends Prepared base s t ra where
  pc : t.rip = extractPC base
  args : Quic.HkdfExtract.X86_64.pointers t = extractArgs last (pointers base s)

theorem ReadyExtract.entry (r : ReadyExtract base s t last ra) (e : Entry base s) (g : Grants os link base s) :
    Quic.HkdfExtract.X86_64.Entry os (extractPC base) t := by
  have h := g.extract t r.available (by rw [r.args];cases last <;> simp [extractArgs])
  obtain ⟨lo,hi,_⟩ := r.stackBounds e (n:=1224) (by decide)
  refine ⟨r.pc,r.live,r.df,h.codeEnd,h.code,h.codeSeparate,h.codeValid,r.valid e,lo,hi,h.area,?_,
    h.sourceValid,h.copyEnd,h.copyLoaded,h.copySeparate,h.zeroEnd,
    h.zeroLoaded,h.zeroSeparate,h.crypto⟩
  rw [Quic.HkdfExtract.X86_64.bottom,r.sp,r.args]
  have c := smaller e (n:=1224) (by decide)
  cases last
  · exact e.inputs.start c
  · exact e.inputs.finish c

def AfterExtract (base : Val) (s t u : Cpu) (last : Bool) (ra : Nat) :=
  Resumed base s u ra ∧ u.regs.rax = 0 ∧
    Quic.HkdfExtract.Post (low s 1224) 1224 (extractArgs last (pointers base s)) t.mem.read u.mem.read

theorem ReadyExtract.finish (r : ReadyExtract base s t last ra) (e : Entry base s) {log}
    (run : Quic.HkdfExtract.X86_64.RunTo os (extractPC base) t u log) : AfterExtract base s t u last ra := by
  obtain ⟨_,_,_,_,_,⟨sp,pc,live,regs,df,ret,post⟩,_⟩ := run
  rw [Quic.HkdfExtract.X86_64.bottom,r.sp,r.args] at post
  refine ⟨r.resume e live pc sp regs df ?_,ret,post⟩
  intro a far w
  apply post.2
  · have z := highAway e (n:=1224) (by decide) far
    change ¬within (low s 1224) 1224 a
    unfold within at *
    omega
  · cases last
    · change ¬within (tls s+88) 32 a
      intro busy
      apply w
      left;left;right
      change within (tls s+88) 96 a
      unfold within at *
      omega
    · exact fun x => w (.inr x)

theorem extractPair (e : Entry base s) (f : Entry base x)
    (g : Grants os link base s) (j : Grants os link base x) (pub : Public s x)
    (r : ReadyExtract base s t last ra) (q : ReadyExtract base x y last ra) :
    ∃ log u v, Extract os base t u log ∧ Extract os base y v log ∧
      AfterExtract base s t u last ra ∧ AfterExtract base x y v last ra := by
  have l := r.entry e g
  have m := q.entry f j
  have ⟨sp,ret⟩ := r.public q.toPrepared pub
  have same : Quic.HkdfExtract.X86_64.Public t y :=
    ⟨sp,by rw [r.args,q.args,samePointers pub],ret⟩
  obtain ⟨log,⟨a,b,u,h⟩,⟨c,d,v,jj⟩⟩ := Quic.HkdfExtract.X86_64.equal os (extractPC base) t y l m same
  have w : Quic.HkdfExtract.X86_64.RunTo os (extractPC base) t u log := ⟨a,b,h⟩
  have z : Quic.HkdfExtract.X86_64.RunTo os (extractPC base) y v log := ⟨c,d,jj⟩
  exact ⟨log,u,v,⟨l,w⟩,⟨m,z⟩,r.finish e w,q.finish f z⟩

end Quic.HandshakeKeys.X86_64
