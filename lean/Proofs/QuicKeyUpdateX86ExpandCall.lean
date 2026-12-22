import Proofs.QuicKeyUpdateX86Children
import Proofs.QuicDeriveSecretX86Exit
namespace Quic.KeyUpdate.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.KeyUpdate.Registered
open Quic.MessageHash (offset)
open Quic.HkdfExtract (atByte within)
open Quic.ExpandLabel.X86_64 (OS)
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {base : Val} {s t u v : Cpu} {a : Val} {os : OS}

variable {x y : Cpu} {d : Side} {ra : Nat}

theorem tmpNat (e : Entry base s) : (work s+32).toNat = s.regs.rsp.toNat-104 := by
  rw [show work s+32 = spillAddress s 13 by unfold work spillAddress;bv_omega]
  exact slotNat e (by decide)

theorem workSpan (e : Entry base s) :
    Quic.ExpandLabel.Span (low s 1432) 1440 (pointers base s).tmp 32 := by
  have := e.stackLower
  have := e.stackUpper
  change Quic.ExpandLabel.Span _ _ (work s+32) 32
  constructor
  · rw [tmpNat e];omega
  · unfold within
    rw [tmpNat e,lower e (by decide)]
    intros
    omega

theorem scope (e : Entry base s) : Covers (bottom s) 1856 (low s 1432) 1432 := by
  have := e.stackLower
  unfold Covers within
  rw [bottomNat e,lower e (by decide)]
  intros
  omega

structure ReadyExpand (base : Val) (s t : Cpu) (d : Side) (ra : Nat) : Prop extends Prepared base s t ra where
  pc : t.rip = expandPC base
  args : Quic.ExpandLabel.X86_64.pointers t = expand (pointers base s) d

theorem ReadyExpand.entry (r : ReadyExpand base s t d ra) (e : Entry base s) (g : Grants os base s) :
    Quic.ExpandLabel.X86_64.Entry os (expandPC base) t := by
  have h := g.expand t (r.available e) d r.args
  obtain ⟨lo,hi,_⟩ := r.stackBounds e (n:=1432) (by decide)
  refine ⟨r.pc,r.live,r.df,h.codeEnd,h.code,h.codeSeparate,h.codeValid,r.valid e,lo,hi,h.area,?_,
    h.secretValid,h.labelValid,h.contextValid,h.dstValid,h.copyEnd,
    h.copyLoaded,h.copySeparate,h.bodiesFree,h.shaFree,h.crypto⟩
  rw [Quic.ExpandLabel.X86_64.bottom,r.sp,r.args]
  exact e.inputs.forExpand (smaller e (n:=1432) (by decide)) d (workSpan e)

def AfterExpand (base : Val) (s t u : Cpu) (d : Side) (ra : Nat) :=
  Resumed base s u ra ∧
    Quic.ExpandLabel.Post (low s 1432) 1432 (expand (pointers base s) d) t.mem.read u.mem.read ∧
    u.regs.r12 = t.regs.r12 ∧ u.regs.r13 = t.regs.r13 ∧
    u.mem.readSize .q (work s) = t.mem.readSize .q (work s)

theorem ReadyExpand.finish (r : ReadyExpand base s t d ra) (e : Entry base s) {log}
    (run : Quic.ExpandLabel.X86_64.RunTo os (expandPC base) t u log) : AfterExpand base s t u d ra := by
  obtain ⟨_,_,_,_,_,⟨sp,pc,live,regs,df,ret,post⟩,_⟩ := run
  rw [Quic.ExpandLabel.X86_64.bottom,r.sp,r.args] at post
  have workEq : u.mem.readSize .q (work s) = t.mem.readSize .q (work s) := by
    apply read_word_unchanged
    intro i hi
    have ws : (work s + BitVec.ofNat 64 i).toNat = s.regs.rsp.toNat - 8*17+i :=
      slotByte e (n:=17) (by decide) hi
    have := e.stackLower
    apply post.2
    · change ¬within (low s 1432) 1432 _
      unfold within
      rw [lower e (by decide)]
      omega
    · change ¬within (work s+32) 32 _
      unfold within
      rw [tmpNat e]
      omega
  refine ⟨r.resume e live pc sp regs df ?_,post,congrArg (fun z => z.2.2.1) regs,
    congrArg (fun z => z.2.2.2.1) regs,workEq⟩
  intro a far w
  apply post.2
  · have z := highAway e (n:=1432) (by decide) far
    change ¬within (low s 1432) 1432 a
    unfold within at *
    omega
  · change ¬within (work s+32) 32 a
    unfold within
    rw [tmpNat e]
    have := e.stackLower
    unfold high at far
    omega

theorem expandPair (e : Entry base s) (f : Entry base x)
    (g : Grants os base s) (j : Grants os base x) (pub : Public s x)
    (r : ReadyExpand base s t d ra) (q : ReadyExpand base x y d ra) :
    ∃ log u v, Update os base t u log ∧ Update os base y v log ∧
      AfterExpand base s t u d ra ∧ AfterExpand base x y v d ra := by
  have l := r.entry e g
  have m := q.entry f j
  have ⟨sp,ret⟩ := r.public q.toPrepared pub
  have same : Quic.ExpandLabel.X86_64.Public t y :=
    ⟨sp,by rw [r.args,q.args,samePointers pub],ret⟩
  obtain ⟨log,u,v,w,z⟩ := Quic.DeriveSecret.X86_64.pair os (expandPC base) t y l m same
  exact ⟨log,u,v,⟨l,w⟩,⟨m,z⟩,r.finish e w,q.finish f z⟩

end Quic.KeyUpdate.X86_64
