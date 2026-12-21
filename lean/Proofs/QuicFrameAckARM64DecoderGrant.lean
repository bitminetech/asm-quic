import Proofs.QuicFrameAckARM64Setup
import Proofs.QuicFrameAckDecoderProfile
import Expected.QuicV3ARM64

namespace Quic.FrameAck.ARM64

open Arm64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.TPRead.Registered (readsImage)
open Quic.StreamFree.Registered (wordAt submem subvalid)
open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamAdvance.ARM64 (MemoryFrame)

set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}
    {s : Arm64.State} {j : TripleSite} {i : Nat}

structure DecoderLease (a : Invocation os) : Prop where
  code : TripleCode os.profile a.b
  text : readsImage a.initial.mem.read8 (a.b.child .triple) (V3.Linked.text os.profile)
  image : ∀ m : Memory,
    (∀ v, (tripleCode os.profile a.b).Contains v → m.read8 v = a.initial.mem.read8 v) →
    (∀ v, m.perm v = a.initial.mem.perm v) → V3.ARM64.HasImage (a.b.child .triple) m

structure DecoderReady (a : Invocation os) (s : Arm64.State) (j : TripleSite) (i : Nat) : Prop where
  frame : Framed a s
  ordered : i ≤ a.b.stop
  first : wordAt (bytes s.mem) (j.args os.profile a.b i).bounds = BitVec.ofNat 64 i
  stop : wordAt (bytes s.mem) ((j.args os.profile a.b i).bounds+8) = BitVec.ofNat 64 a.b.stop
  pc : s.pc = a.b.child .triple
  live : s.status = .Running
  sp : s.sp = childSP os.profile a.b
  packet : reg s 0 = a.b.packet
  bounds : reg s 1 = (j.args os.profile a.b i).bounds
  output : reg s 2 = (j.args os.profile a.b i).output
  link : reg s 30 = (j.args os.profile a.b i).ret

theorem decoderFixed (d : DecoderLease a) (h : DecoderReady a s j i)
    (v : Address) (hit : (tripleCode os.profile a.b).Contains v) :
    s.mem.read8 v = a.initial.mem.read8 v :=
  MemoryFrame.outside h.frame v (d.code.fixed v hit).notWritable

theorem decoderLoaded (e : Loaded l a) (d : DecoderLease a) (h : DecoderReady a s j i) :
    V3.Loaded (j.data e.located e.link e.incoming.1 e.geometry d.code h.ordered)
      s.mem.read8 s.mem.read64 := by
  have g := e.geometry
  have valid := j.boundsValid g i
  have right := Quic.HeapAlloc.Registered.inside_offset valid (d := 8) (w := 8)
    (by change 8+8 ≤ 16;decide) (by decide)
  have fit : (j.args os.profile a.b i).bounds.toNat+8 ≤ 2^64 := by
    change (j.args os.profile a.b i).bounds.toNat+16 ≤ 2^64 at valid
    omega
  refine ⟨j.sourceHolds i ?_,?_,(read_word _ _ fit).trans h.first,
    (read_word _ _ (subvalid valid right)).trans h.stop⟩
  · exact (Framed.text e h.frame).linked
  · intro n hn
    have hit := Quic.HeapAlloc.Registered.inside_offset d.code.valid (d := n) (w := 1) hn (by decide)
    exact (decoderFixed d h _ (submem hit (by simp [Region.Contains,tripleCode,
      TripleSite.data,TripleSite.args,Quic.Lookup.atByte]))).trans (d.text n hn)

def decoderOS : OS → V3.ARM64.OS
  | .linux => .linux
  | .windows => .windows
  | .macos => .macos

theorem decoderOS_eq (os : OS) : os.profile = (decoderOS os).profile := by cases os <;> rfl

def decoderInvocation (e : Loaded l a) (d : DecoderLease a) (h : DecoderReady a s j i) :
    V3.ARM64.Call (decoderOS os) where
  d := decoderProfile (decoderOS_eq os) (j.data e.located e.link e.incoming.1 e.geometry d.code h.ordered)
  s := s
  loaded := profileLoaded (decoderOS_eq os) (decoderLoaded e d h)
  pc := h.pc
  live := h.live
  sp := h.sp
  packet := h.packet
  bounds := h.bounds
  output := h.output
  link := h.link
  code := d.image s.mem (decoderFixed d h) (MemoryFrame.perm h.frame)
  read := by
    intro v n ok
    change V3.CanRead (decoderOS os).profile (j.args os.profile a.b i) v n at ok
    rw [← decoderOS_eq] at ok
    exact Framed.read e h.frame v n (j.load (i := i) e.geometry ok).2.2
  write := by
    intro v n ok
    obtain ⟨rfl,wr,_⟩ := j.store (v := v) (n := n) (i := i) e.geometry ok
    exact Framed.write e h.frame v 8 wr

end Quic.FrameAck.ARM64
