import Proofs.QuicOnClientHelloReply
import Proofs.QuicOnClientHelloX86Certify

namespace Quic.OnClientHello.X86_64
open X86
open Quic.Baseline Quic.OnClientHello.Registered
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

open Quic.TPRead (Wire)
open Quic.StreamFree.Registered (wordWritten)

structure Arrived (a : Invocation os) (k : Field) (origin t : Cpu)
    (cur : Address) (hi lo : UInt8) : Prop where
  pc : t.rip = a.b.child .rd16
  frame : Framed a t
  live : t.ms = none
  returning : t.mem.readSize .q t.regs.rsp = resume k a.b
  sp : t.regs.rsp = a.b.fp os.profile - 8
  arg : Quic.Rd16.X86_64.input t = slot os.profile a.b 0
  cap : Quic.Rd16.X86_64.availablePtr t = slot os.profile a.b 8
  out : Quic.Rd16.X86_64.output t = slot os.profile a.b 16
  len : Quic.Rd16.X86_64.available t = 2
  kept : ∀ i : GPR, i ≠ .rax → i ≠ .rsp → i ≠ .rdi → i ≠ .rsi → i ≠ .rdx →
    t.regs.get i = origin.regs.get i
  ambient : Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient origin
  args : DecoderArgs os.profile a.b (bytes origin.mem) (bytes t.mem) cur hi lo

def invokeLog (k : Field) (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 (callOffset k),5,[(.write,b.fp p-8,8)]⟩]

theorem arrive (k : Field) (e : Loaded l a) (z : DecoderImage a) (c : Children Cpu)
    {cur : Address} {hi lo : UInt8} {xs : Wire}
    (f : Framed a s) (live : s.ms = none) (sp : s.regs.rsp = a.b.fp os.profile)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (wordOffset k))
    (start : s.regs.rdi = cur) (stop : s.regs.rsi = a.b.stop)
    (input : Span a.b (bytes s.mem) cur (hi::lo::xs)) :
    ∃ t, Route engine os.profile a.b c
      ((prepareLog k os.profile a.b cur).map Observation.step ++
       (invokeLog k os.profile a.b).map Observation.step) s t ∧
      Arrived a k s t cur hi lo := by
  have g := e.geometry
  obtain ⟨u,pre,fr,alive,here,done,stk,arg,cap,out,kept,amb⟩ :=
    prepareWord k e c f live sp pc start stop input
  let t := callDecoder k u
  have site : u.rip = a.b.entry + BitVec.ofNat 64 (callOffset k) := here
  have target : t.rip = a.b.child .rd16 := by
    change u.rip + 5 + distance k = _
    rw [site,branchTarget e]
  have ret : u.rip + 5 = resume k a.b := by
    rw [site,resume,BitVec.add_assoc,BitVec.ofNat_add];rfl
  have canon : canonical (a.b.child .rd16) = true := by
    simpa [Rd16.relativeAddress] using z.canonicalCode 0 (by decide)
  have call := decoderStep k e fr alive site canon
  rw [site,stk] at call
  have arch : os.profile.stack = 8 := by cases os <;> rfl
  have ok := (g.retSlot arch).1
  have scope : Scoped os.profile a.b (invokeLog k os.profile a.b) :=
    .cons (g.observed (d := callOffset k) (by rw [size os];cases k <;> decide)
      (by decide) (singleAccess (x := (.write,a.b.fp os.profile-8,8))
        (show writes os.profile a.b (a.b.fp os.profile-8) 8 from .inr (.inl ok)))) .empty
  obtain ⟨frame,mem⟩ := store_at (t := t) (x := a.b.fp os.profile-8) (w := resume k a.b)
    e fr (.inr (.inl ok)) (by rw [← stk,← ret];rfl)
  have args := done.pushed g arch mem
  have st : t.regs.rsp = a.b.fp os.profile - 8 := by change u.regs.rsp - 8 = _; rw [stk]
  refine ⟨t,pre.append (.block call scope),target,frame,alive,?_,st,arg,cap,out,?_,?_,amb,args⟩
  · rw [st,read_word _ _ (subvalid g.scratch ok)]
    change wordAt (bytes t.mem) _ = _
    rw [mem,wordWritten]
  · change t.mem.readSize .q u.regs.rsi = _
    rw [cap,read_word _ _ (g.slotValid (i := 8) (n := 8) (by omega) (by decide))]
    exact args.count
  · intro i ne nr n1 n2 n3
    rw [← kept i ne n1 n2 n3]
    cases i <;> first | rfl | contradiction

end Quic.OnClientHello.X86_64
