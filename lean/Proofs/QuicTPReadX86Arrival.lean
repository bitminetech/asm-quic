import Proofs.QuicTPReadX86Invoke

namespace Quic.TPRead.X86_64
open X86
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

open Quic.Vget (relativeAddress)
open Quic.TPWrite.X86_64 (byteRead)
variable {t : Cpu}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}

variable {origin : Cpu} {k : ReadKind}

structure Arrived (a : Invocation os) (k : ReadKind) (origin t : Cpu)
    (cur last : Address) (wire : Wire) : Prop where
  frame : Framed a t
  live : t.ms = none
  pc : t.rip = a.b.child .varint
  returning : t.mem.readSize .q t.regs.rsp = resume k a.b
  sp : t.regs.rsp = a.b.stackBase os.profile
  input : Quic.Vget.X86_64.input t = a.b.slot os.profile
  capacity : Quic.Vget.X86_64.availablePtr t = arg os.profile a.b 8
  output : Quic.Vget.X86_64.output t = arg os.profile a.b 16
  size : Quic.Vget.X86_64.available t = count wire
  ambient : Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient origin
  kept : Retained origin t
  args : Arguments os.profile a.b (bytes origin.mem) (bytes t.mem) cur last wire
  data : Stores t.mem.read (a.b.slot os.profile) (window wire)

def invokeLog (k : ReadKind) (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 (callOffset k),5,[(.write,b.stackBase p,8)]⟩]

open Quic.StreamFree.Registered (written wordWritten wordPreserved)

theorem returnArea (g : Geometry os.profile a.b) :
    inside (a.b.scratch os.profile) (a.b.stackBase os.profile) 8 ∧
    (a.b.stackBase os.profile).toNat + 8 ≤ (a.b.slot os.profile).toNat := by
  have stack : os.profile.stack = 8 := by cases os <;> decide
  have lo : frame os.profile + os.profile.stack ≤ a.b.sp.toNat := g.below
  have a1 := g.fp_nat
  have a2 := g.child_nat
  have a3 := g.slot_nat
  have a4 := g.stage_nat
  have : stageOffset os.profile = 96 := by cases os <;> rfl
  simp only [inside,Buffers.scratch,writable]
  omega

theorem pushed (g : Geometry os.profile a.b)
    (h : Arguments os.profile a.b (bytes origin.mem) (bytes s.mem) cur last wire)
    (data : Stores s.mem.read (a.b.slot os.profile) (window wire))
    (mem : bytes t.mem = written (bytes s.mem) (a.b.stackBase os.profile) (resume k a.b)) :
    Arguments os.profile a.b (bytes origin.mem) (bytes t.mem) cur last wire ∧
    Stores t.mem.read (a.b.slot os.profile) (window wire) := by
  have low := (returnArea (a := a) g).2
  have stack : os.profile.stack = 8 := by cases os <;> decide
  have away (x : Address) (ok : ¬ (Region.mk (a.b.stackBase os.profile) 8).Contains x) :
      bytes t.mem x.toNat = bytes s.mem x.toNat := by
    rw [mem]
    unfold Region.Contains at ok
    simp only [written,Quic.HeapAlloc.Write.apply,ok,if_false]
  have change : ScratchChange os.profile a.b (bytes s.mem) (bytes t.mem) := by
    intro v hv
    apply away
    exact fun hit => hv (.inr (by rw [stack];exact hit))
  have preserved (i : Nat) (hi : i ≤ 40) :
      wordAt (bytes t.mem) (arg os.profile a.b i) = wordAt (bytes s.mem) (arg os.profile a.b i) := by
    have := g.argNat hi
    rw [mem,wordPreserved _ _ _ _ (by omega)]
  refine ⟨⟨h.change.trans change,(preserved 32 (by decide)).trans h.src,
    fun x86 => (preserved 40 (by decide)).trans (h.stop x86),
    (preserved 8 (by decide)).trans h.size⟩,?_⟩
  intro i hi
  rw [← data i hi]
  have fit : i < 8 := by rw [copy_size] at hi;omega
  have addr := (g.slot_part (i := i) (n := 1) (by omega) (by omega)).2
  let v := relativeAddress (a.b.slot os.profile) i
  have eq := away v (by unfold Region.Contains;dsimp only [v];omega)
  change Quic.StreamAdvance.X86_64.bytes t.mem v.toNat = Quic.StreamAdvance.X86_64.bytes s.mem v.toNat at eq
  rw [Quic.StreamAdvance.X86_64.bytes_address,Quic.StreamAdvance.X86_64.bytes_address] at eq
  exact congrArg UInt8.toBitVec eq

theorem arrive (e : Loaded l a) (c : Children Cpu)
    (h : Caller a k origin s cur last wire) (dest : canonical (a.b.child .varint) = true) :
    ∃ t, Route engine os.profile a.b c ((invokeLog k os.profile a.b).map Observation.step) s t ∧
      Arrived a k origin t cur last wire := by
  let u := callDecoder k s
  have g := e.geometry
  have stack : s.regs.rsp - 8 = a.b.stackBase os.profile := by
    rw [h.sp,Buffers.fp,Buffers.stackBase,BitVec.sub_sub]
    cases os <;> rfl
  have ret : s.rip + 5 = resume k a.b := by
    rw [h.pc,resume,BitVec.add_assoc,BitVec.ofNat_add];rfl
  have call := decoderStep k e h.frame h.live h.pc dest
  rw [stack,h.pc] at call
  have ok := (returnArea (a := a) g).1
  have scope : Scoped os.profile a.b (invokeLog k os.profile a.b) :=
    .cons (g.observed (d := callOffset k) (by rw [size os];cases k <;> decide)
      (by decide) (singleAccess (x := (.write,a.b.stackBase os.profile,8))
        (show writes os.profile a.b (a.b.stackBase os.profile) 8 from .inr ok))) .empty
  obtain ⟨f,mem⟩ := store_at (t := u) (w := resume k a.b) e h.frame (.inr ok)
    (by rw [← stack,← ret];rfl)
  obtain ⟨args,data⟩ := pushed (a := a) g h.args h.data mem
  have returned : u.mem.readSize .q u.regs.rsp = resume k a.b := by
    change u.mem.readSize .q (s.regs.rsp-8) = _
    rw [stack,read_word _ _ (subvalid g.scratch ok)]
    change wordAt (bytes u.mem) (a.b.stackBase os.profile) = _
    rw [mem,wordWritten]
  have cap : Quic.Vget.X86_64.availablePtr u = arg os.profile a.b 8 := h.capacity
  refine ⟨u,.block call scope,f,h.live,?_,returned,stack,h.input,cap,h.output,?_,h.ambient,?_,args,data⟩
  · change s.rip + 5 + distance k = _
    rw [h.pc,branchTarget e]
  · rw [Quic.Vget.X86_64.available,cap,read_word _ _ (g.argFit (by decide)),args.size]
  · intro j hj
    rw [← h.kept j hj]
    simp at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

end Quic.TPRead.X86_64
