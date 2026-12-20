import Proofs.QuicOnClientHelloX86OctetReadField
import Proofs.QuicOnClientHelloRemaining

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

structure SessionLengthAt (a : Invocation os) (s : Cpu) (xs : Wire) (off : Nat) : Prop where
  exit : ExitAt a s off
  outside : ∀ v : Address, ¬ (a.b.scratch os.profile).Contains v →
    bytes s.mem v.toNat = bytes a.initial.mem v.toNat
  tail : Span a.b (bytes s.mem) (a.b.start+2+32+1) xs
  conn : s.regs.rbx = a.b.connection
  limit : s.regs.r13 = a.b.stop
  work : s.regs.r14 = a.b.work
  tls : s.regs.rbp = a.b.tls
  base : s.regs.r15 = a.b.stateBase
  key : wordAt (bytes s.mem) (cell os.profile a.b 8) = 0
  group : wordAt (bytes s.mem) (cell os.profile a.b 24) = 0
  flags : wordAt (bytes s.mem) (cell os.profile a.b 0) = 0
  direction : s.flags.df = false
  next : s.regs.rax = (a.b.start+2+32+1)

def lengthLog (p : Profile) (b : Buffers) (α : Type) :=
  advanceLog p b (Sum (List Rd8.TraceEvent) α) False ++
    Octet.fieldLog .session p b (b.start+2+32) α

theorem readSessionLength (e : Loaded l a) (z : DecoderImage a) (y : Octet.DecoderImage a)
    (rest : Children Cpu) {xs ys : Wire} {n : Nat}
    (field : OnEE.word (incomingWire a.b (bytes a.initial.mem)) = some (771,xs))
    (sid : OnClientHello.byte (xs.drop 32) = some (n,ys)) :
    ∃ t, Route engine os.profile a.b (decodedChildren a (Octet.decodedChildren a rest))
      (lengthLog os.profile a.b rest.Log) a.initial t ∧ SessionLengthAt a t ys 243 ∧
      t.regs.rdx = BitVec.ofNat 64 n := by
  obtain ⟨hi,wire,read,_⟩ := byte_read sid
  have enough : ¬ xs.length < 32 := by
    intro small
    rw [List.drop_eq_nil_of_le (by omega)] at wire
    contradiction
  have nonempty : xs.drop 32 ≠ [] := by rw [wire];simp
  obtain ⟨s,init,h⟩ := advanceRandom e z (Octet.decodedChildren a rest) field
  rw [if_neg enough,if_neg nonempty] at h
  have live := h.tail
  rw [wire] at live
  obtain ⟨t,run,r⟩ := Octet.readField .session e y rest
    h.exit.frame h.exit.live h.exit.sp h.exit.pc h.cursor h.direction live read
  have change := r.reply.changed
  have more : Span a.b (bytes s.mem) (a.b.start+2+32+1) ys :=
    Span.advance (xs := [hi]) live
  refine ⟨_,?_,⟨r.exit h.exit,?_,more.preserved e.geometry (fun v ok _ => change.outside v ok),
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,r.next⟩,r.result⟩
  · simp only [advanceLog,if_neg enough] at init
    unfold lengthLog advanceLog
    exact init.append run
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
