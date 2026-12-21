import Proofs.QuicFrameAckX86Setup
import Proofs.QuicFrameAckDecoderProfile
import Expected.QuicV3X86_64

namespace Quic.FrameAck.X86_64

open X86
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.TPRead.Registered (readsImage)
open Quic.StreamFree.Registered (wordAt submem subvalid)
open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamAdvance.X86_64 (MemoryFrame)

set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}
    {s : Cpu} {j : TripleSite} {i : Nat}

structure DecoderLease (a : Invocation os) : Prop where
  code : TripleCode os.profile a.b
  text : readsImage a.initial.mem.read (a.b.child .triple) (V3.Linked.text os.profile)
  exec : ∀ v, (tripleCode os.profile a.b).Contains v → a.executable v ∧ canonical v = true

structure DecoderReady (a : Invocation os) (s : Cpu) (j : TripleSite) (i : Nat) : Prop where
  frame : Framed a s
  ordered : i ≤ a.b.stop
  first : wordAt (bytes s.mem) (j.args os.profile a.b i).bounds = BitVec.ofNat 64 i
  stop : wordAt (bytes s.mem) ((j.args os.profile a.b i).bounds+8) = BitVec.ofNat 64 a.b.stop
  pc : s.rip = a.b.child .triple
  live : s.ms = none
  sp : s.regs.rsp = childSP os.profile a.b
  packet : s.regs.rdi = a.b.packet
  bounds : s.regs.rsi = (j.args os.profile a.b i).bounds
  output : s.regs.rdx = (j.args os.profile a.b i).output
  link : s.mem.readSize .q (childSP os.profile a.b) = (j.args os.profile a.b i).ret
  direction : s.flags.df = false

theorem decoderFixed (d : DecoderLease a) (h : DecoderReady a s j i)
    (v : Address) (hit : (tripleCode os.profile a.b).Contains v) :
    s.mem.read v = a.initial.mem.read v :=
  h.frame v (d.code.fixed v hit).notWritable

theorem decoderLoaded (e : Loaded l a) (d : DecoderLease a) (h : DecoderReady a s j i) :
    V3.Loaded (j.data e.located e.link e.incoming.1 e.geometry d.code h.ordered)
      s.mem.read (s.mem.readSize .q) := by
  have g := e.geometry
  have valid := j.boundsValid g i
  have right := Quic.HeapAlloc.Registered.inside_offset valid (d := 8) (w := 8)
    (by change 8+8 ≤ 16;decide) (by decide)
  have fit : (j.args os.profile a.b i).bounds.toNat+8 ≤ 2^64 := by
    change (j.args os.profile a.b i).bounds.toNat+16 ≤ 2^64 at valid
    omega
  refine ⟨j.sourceHolds i ?_,?_,(read_word _ _ fit).trans h.first,
    (read_word _ _ (subvalid valid right)).trans h.stop⟩
  · have text := (Framed.text e h.frame).wrapper
    cases os <;> exact text
  · intro n hn
    have hit := Quic.HeapAlloc.Registered.inside_offset d.code.valid (d := n) (w := 1) hn (by decide)
    exact (decoderFixed d h _ (submem hit (by simp [Region.Contains,tripleCode,
      TripleSite.data,TripleSite.args,Quic.Lookup.atByte]))).trans (d.text n hn)

def decoderOS : OS → V3.X86_64.OS
  | .linux => .linux
  | .windows => .windows
  | .macos => .macos

theorem decoderOS_eq (os : OS) : os.profile = (decoderOS os).profile := by cases os <;> rfl

def decoderInvocation (e : Loaded l a) (d : DecoderLease a) (h : DecoderReady a s j i) :
    V3.X86_64.Call (decoderOS os) where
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
  direction := h.direction
  canon := by
    intro r mem v hv
    have g := e.geometry
    let args := j.args os.profile a.b i
    change r ∈ [args.bytes,args.header,args.result,args.stack (decoderOS os).profile,
      args.code (decoderOS os).profile,args.source (decoderOS os).profile (j.edge os.profile)] at mem
    rw [← decoderOS_eq] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact (e.readable v (.inr (.inr (.inl hv)))).2
    · exact (e.readable v (j.inputs (i := i) g
        (r := (j.args os.profile a.b i).header) (by simp) hv).1).2
    · exact (e.writable v (j.resultAccess (i := i) g hv).1).2
    · exact (e.readable v (j.inputs (i := i) g
        (r := (j.args os.profile a.b i).stack os.profile) (by simp) hv).1).2
    · exact (d.exec v hv).2
    · exact (e.executable v (submem (j.sourceInside g i) hv)).2
  canonicalReturn := (e.executable _ (j.returnInside e.geometry i)).2

end Quic.FrameAck.X86_64
