import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameX86GateImage
import Proofs.QuicStreamFrameX86PutAdmit

namespace Quic.StreamFrame.X86_64
open X86
open Quic.Baseline Quic.StreamFrame.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

variable {t : Cpu} {k : Field}
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.TPWrite.X86_64 (read_word)

structure PutBack {os : OS} (a : Invocation os) (k : Field) (fit : representable a.b.q) (s t : Cpu) : Prop where
  framed : Framed a t
  result : Served os.profile a.b fit k (bytes s.mem) (bytes t.mem)

  pc : t.rip = continuation (a.calls (k.site os.profile))
  live : t.ms = none
  sp : t.regs.rsp = a.b.fp os.profile
  ambient : Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient s
  zero : t.regs.rax = 0
  kept : t.regs = {s.regs with rax := t.regs.rax, rcx := t.regs.rcx, r8 := t.regs.r8, rsp := s.regs.rsp + 8}

theorem byteAtAddress (m : Mem) (x : Address) :
    bytes m x.toNat = UInt8.ofBitVec (m.read x) :=
  Quic.StreamAdvance.X86_64.bytes_address m x

theorem AtPut.back (h : AtPut a k s) (e : Loaded l a) (z : PutImage a)
    {log : PutLog} (ran : Vput.X86_64.final (a.b.child .varint) s = some (t,log)) :
    PutBack a k h.fit s t := by
  have entry := h.core e z
  rw [e.bound.child k] at entry
  have g := e.geometry
  obtain ⟨num,len⟩ := h.data e
  have result := Vput.X86_64.equal.referenceOutput _ _ entry _ _ ran
  rw [k.success _ h.fit num len entry.valueBound] at result
  dsimp only at result
  obtain ⟨zero,size,wire⟩ := result
  rw [h.out,read_word _ _ (subvalid g.scratch (subinside (k.outArea g) (includes (by decide))))] at size
  rw [h.out] at wire
  have frame := Vput.X86_64.equal.memoryBounds _ _ entry _ _ ran
  change ∀ addr, (∀ i < 8 + Vput.widthClass (Vput.X86_64.value s), addr ≠
    s.regs.rdx + BitVec.ofNat 64 i) → t.mem.read addr =
      s.mem.read addr at frame
  rw [num,k.width _ h.fit,h.out] at frame
  have same : MemoryFrame (Region.mk (k.out os.profile a.b) 16).Contains s.mem t.mem := by
    exact fun x hx => frame _ (k.outAddress g x hx (k.small _ h.fit))

  have result : Served os.profile a.b h.fit k (bytes s.mem) (bytes t.mem) := by
    refine ⟨⟨size,?_⟩,?_⟩
    · intro i hi
      rw [byteAtAddress,wire i hi]
    · intro x hx
      rw [byteAtAddress,byteAtAddress,frame x (k.outAddress g x hx (k.small _ h.fit))]
  have framed : Framed a t := h.framed.extend (MemoryFrame.weaken same
    (fun _ hit => .inr (.inr (.inr (submem (k.outArea g) hit)))))

  obtain ⟨pc,live,regs⟩ := Vput.X86_64.equal.callingConvention _ _ entry _ _ ran
  obtain ⟨q,run,_,_,_,_,_,ambient⟩ := Vput.X86_64.expectedRun _ _ entry
  have eq : q = t := congrArg Prod.fst (Option.some.inj (run.symm.trans ran))
  subst q
  refine ⟨framed,result,pc.trans h.link,live,?_,ambient,zero,regs⟩
  rw [regs]
  change s.regs.rsp + 8 = _
  rw [h.sp,childSP,show os.profile.stack = 8 by cases os <;> rfl]
  bv_omega

theorem AtPut.invoke (h : AtPut a k s) (e : Loaded l a) (z : PutImage a)
    (ring : Load os.profile) (rest : Children Cpu) :
    let log := putLog os.profile a.b (continuation (a.calls (k.site os.profile))) k
    ∃ t, Route engine os.profile a.b (gateChildren a ring (varintChildren a rest))
      [.nested .varint (.inr (.inl log))] s t ∧ PutBack a k h.fit s t := by
  intro log
  obtain ⟨num,len⟩ := h.data e
  obtain ⟨u,route,ran⟩ := runPut e ring rest (j := k) (h.granted e z) (congrArg some h.pc)
    h.arg h.cap h.out h.sp h.link num len
  exact ⟨u,route,h.back e z ran⟩

end Quic.StreamFrame.X86_64
