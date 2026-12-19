import Proofs.QuicTPReadX86Certify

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

theorem Arrived.log (h : Arrived a k origin s cur last wire) :
    Quic.Vget.X86_64.expectedTrace (a.b.child .varint) s = varintLog os.profile a.b wire := by
  have width := scratch_width h.data (show (Quic.Vget.X86_64.available s).toNat = (window wire).length by rw [h.size,count_eq])
  rw [Quic.Vget.X86_64.expectedTrace,Quic.Vget.X86_64.selectedWidth,h.input,width,h.capacity,h.output,h.size,h.sp]
  rfl

theorem Arrived.execute (h : Arrived a k origin s cur last wire) (e : Loaded l a)
    (z : DecoderGrant a) (rest : Children Cpu) (df : origin.flags.df = false) :
    ∃ t, Route engine os.profile a.b (decodedChildren a rest)
      [.nested .varint (.inl (varintLog os.profile a.b wire))] s t ∧
      (varintLog os.profile a.b wire).length ≤ 67 ∧
      t.rip = resume k a.b ∧ Quic.Vget.X86_64.NormalReturn s t ∧
      t.mem = Quic.Vget.X86_64.referenceMemory s := by
  have cert := h.certify e z df
  have entry := h.entry e z df
  obtain ⟨t,fetch,mem,ret,bound,_⟩ := Decoder.run entry
  rw [h.log] at fetch bound
  have run : Quic.Vget.X86_64.Fetched (a.b.child .varint) s (varintLog os.profile a.b wire) t := fetch
  have done : t.rip = resume k a.b := ret.1.trans h.returning
  have before := beforeReturn e k wire
  have jump : decoderReturn a s t := by
    refine ⟨_,run,?_,ret.1⟩
    rw [h.returning]
    exact before
  have unique : ∀ u, decoderReturn a s u → t = u := by
    rintro u ⟨log,steps,away,exit⟩
    rw [h.returning] at exit away
    exact firstUnique run steps before away done exit
  have witness : decoderWitness a s t (varintLog os.profile a.b wire) := by
    have kind : (callSite (decoderSite os k)).kind = .varint := by cases os <;> cases k <;> rfl
    exact ⟨decoderSite os k,kind,cert,(h.log).symm,fetch,ret,mem,bound⟩
  exact ⟨t,.call .varint (decoderPresent os) (congrArg some h.pc) jump witness unique,Nat.le_trans bound (by decide),done,ret,mem⟩

theorem Arrived.result (h : Arrived a k origin s cur last wire)
    (ret : Quic.Vget.X86_64.NormalReturn s t) (mem : t.mem = Quic.Vget.X86_64.referenceMemory s) :
    t.regs.rax = decodedStatus wire ∧
    t.mem = decodedMemory wire s.mem (fun w v =>
      (s.mem.writeSize .q (arg os.profile a.b 16) w).writeSize .q (arg os.profile a.b 24) v) := by
  have addr : relativeAddress (arg os.profile a.b 16) 8 = arg os.profile a.b 24 := by
    unfold arg relativeAddress
    rw [BitVec.add_assoc];rfl
  constructor
  · rw [ret.2.2.2]
    change Quic.Vget.statusWord (Quic.Vget.X86_64.available s) s.mem.read (Quic.Vget.X86_64.input s) = _
    rw [h.input,decoderStatus h.data h.size]
  · rw [mem,Quic.Vget.X86_64.referenceMemory,h.input,h.output,addr,decoderMemory h.data h.size]

end Quic.TPRead.X86_64
