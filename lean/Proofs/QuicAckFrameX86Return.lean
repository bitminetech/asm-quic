import Proofs.QuicAckFrameServed
import Proofs.QuicAckFrameX86Journal

namespace Quic.AckFrame.X86_64

open X86
open Quic.Baseline Quic.AckFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Cpu}
    {k : Fin 6} {v : Varint}

open EthLib.Networking.Quic (Varint.encodeList)

structure Back {os : OS} (a : Invocation os) (k : Fin 6) (v : Varint) (s t : Cpu) : Prop where
  framed : Framed a t
  result : Served os.profile a.b (bytes s.mem) (bytes t.mem) v

  pc : t.rip = continuation (a.calls k)
  live : t.ms = none
  sp : t.regs.rsp = a.b.fp os.profile
  ambient : Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient s
  zero : t.regs.rax = 0
  kept : t.regs = {s.regs with rax := t.regs.rax, rcx := t.regs.rcx, r8 := t.regs.r8, rsp := s.regs.rsp + 8}

theorem byteAtAddress (m : Mem) (x : Address) :
    bytes m x.toNat = UInt8.ofBitVec (m.read x) :=
  Quic.StreamAdvance.X86_64.bytes_address m x

theorem Prepared.back (h : Prepared a k v s) (e : Loaded l a) (z : Environment a)
    {log : CallLog} (ran : Vput.X86_64.final (a.b.child .put) s = some (t,log)) :
    Back a k v s t := by
  have entry := h.core e z
  rw [e.bound.child k] at entry
  have g := e.geometry
  obtain ⟨num,len⟩ := h.data e
  have result := Vput.X86_64.equal.referenceOutput _ _ entry _ _ ran
  rw [put_success num len entry.valueBound] at result
  dsimp only at result
  obtain ⟨zero,size,wire⟩ := result
  rw [h.out,read_word _ _ g.outCell.fit] at size
  rw [h.out] at wire
  have frame := Vput.X86_64.equal.memoryBounds _ _ entry _ _ ran
  change ∀ addr, (∀ i < 8 + Vput.widthClass (Vput.X86_64.value s), addr ≠
    s.regs.rdx + BitVec.ofNat 64 i) → t.mem.read addr =
      s.mem.read addr at frame
  rw [num,widthNumber,h.out] at frame
  have same : MemoryFrame (Region.mk (a.b.out os.profile) 16).Contains s.mem t.mem := by
    exact fun x hx => frame _ (g.outAddress x hx (length_le v))

  have result : Served os.profile a.b (bytes s.mem) (bytes t.mem) v := by
    refine ⟨?_,size,?_⟩
    · intro x hx
      rw [byteAtAddress,byteAtAddress,frame x (g.outAddress x hx (length_le v))]
    · intro i hi
      rw [← g.wireByte (Nat.lt_of_lt_of_le hi (length_le v)),
        byteAtAddress,wire i hi]
  have framed : Framed a t := h.framed.extend (MemoryFrame.weaken same
    (fun _ hit => .inr (.inr (submem g.outArea hit))))

  obtain ⟨pc,live,regs⟩ := Vput.X86_64.equal.callingConvention _ _ entry _ _ ran
  obtain ⟨q,run,_,_,_,_,_,ambient⟩ := Vput.X86_64.expectedRun _ _ entry
  have eq : q = t := congrArg Prod.fst (Option.some.inj (run.symm.trans ran))
  subst q
  refine ⟨framed,result,pc.trans h.link,live,?_,ambient,zero,regs⟩
  rw [regs]
  change s.regs.rsp + 8 = _
  rw [h.sp,Buffers.childSP,show os.profile.stack = 8 by cases os <;> rfl]
  bv_omega

theorem Prepared.invoke (h : Prepared a k v s) (e : Loaded l a) (z : Environment a) :
    ∃ t, Route engine os.profile a.b (children a)
      [.nested .put (putLog os.profile a.b (continuation (a.calls k)) v)] s t ∧
      Back a k v s t := by
  obtain ⟨u,route,ran⟩ := h.execute e z
  exact ⟨u,route,h.back e z ran⟩

end Quic.AckFrame.X86_64
