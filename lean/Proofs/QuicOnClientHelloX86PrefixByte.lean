import Proofs.QuicOnClientHelloX86MethodSites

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
open Quic.OnEE (word_read)

structure PrefixAt (a : Invocation os) (s : Cpu) (cur mask : Address) (xs : Wire) (off : Nat) : Prop where
  exit : ExitAt a s off
  outside : ∀ v : Address, ¬ (a.b.scratch os.profile).Contains v →
    bytes s.mem v.toNat = bytes a.initial.mem v.toNat
  tail : Span a.b (bytes s.mem) cur xs
  conn : s.regs.rbx = a.b.connection
  limit : s.regs.r13 = a.b.stop
  work : s.regs.r14 = a.b.work
  tls : s.regs.rbp = a.b.tls
  base : s.regs.r15 = a.b.stateBase
  key : wordAt (bytes s.mem) (cell os.profile a.b 8) = 0
  group : wordAt (bytes s.mem) (cell os.profile a.b 24) = 0
  flags : wordAt (bytes s.mem) (cell os.profile a.b 0) = mask
  direction : s.flags.df = false
  next : s.regs.rax = cur

variable {cur mask : Address} {xs ys : Wire}

theorem prefixByte (k : ByteField) (e : Loaded l a) (y : Octet.DecoderImage a)
    (rest : Children Cpu) {n : Nat}
    (h : PrefixAt a s cur mask xs (Octet.wordOffset k)) (start : s.regs.rdi = cur)
    (field : OnClientHello.byte xs = some (n,ys)) :
    ∃ t, Route engine os.profile a.b (decodedChildren a (Octet.decodedChildren a rest))
      (Octet.fieldLog k os.profile a.b cur rest.Log) s t ∧
      PrefixAt a t (cur+1) mask ys (Octet.wordOffset k + 63) ∧
      t.regs.rdx = (BitVec.ofNat 64 n) := by
  obtain ⟨hi,wire,read,_⟩ := byte_read field
  have live := h.tail
  rw [wire] at live
  obtain ⟨t,run,r⟩ := Octet.readField k e y rest
    h.exit.frame h.exit.live h.exit.sp h.exit.pc start h.direction live read
  have change := r.reply.changed
  have more : Span a.b (bytes s.mem) (cur+1) ys :=
    Span.advance (xs := [hi]) live
  refine ⟨_,run,⟨r.exit h.exit,?_,more.preserved e.geometry (fun v ok _ => change.outside v ok),
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,r.next⟩,r.result⟩
  · intro v ok
    exact (change.outside v ok).trans (h.outside v ok)
  · exact (r.kept .rbx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.conn
  · exact (r.kept .r13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.limit
  · exact (r.kept .r14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.work
  · exact (r.kept .rbp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.tls
  · exact (r.kept .r15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.base
  · rw [change.word 8 (by cases os <;> decide) (by cases os <;> decide)]
    exact h.key
  · rw [change.word 24 (by cases os <;> decide) (by cases os <;> decide)]
    exact h.group
  · rw [change.word 0 (by cases os <;> decide) (by cases os <;> decide)]
    exact h.flags
  · exact (congrArg Prod.fst r.ambient).trans h.direction

end Quic.OnClientHello.X86_64
