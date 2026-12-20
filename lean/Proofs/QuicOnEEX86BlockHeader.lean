import Proofs.QuicOnEEX86BlockSites

namespace Quic.OnEE.X86_64
open X86
open Quic.Baseline Quic.OnEE.Registered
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

structure BlockAt (a : Invocation os) (s : Cpu) (xs : Wire) (off : Nat) : Prop where
  exit : ExitAt a s off
  outside : ∀ v : Address, ¬ (a.b.scratch os.profile).Contains v →
    bytes s.mem v.toNat = bytes a.initial.mem v.toNat
  tail : Span a.b (bytes s.mem) (a.b.start+2) xs
  conn : s.regs.rbx = a.b.connection
  limit : s.regs.r13 = a.b.stop
  work : s.regs.r14 = a.b.work
  flags : wordAt (bytes s.mem) (cell os.profile a.b 0) = 0
  direction : s.flags.df = false
  next : s.regs.rax = (a.b.start+2)

def blockLog (p : Profile) (b : Buffers) (α : Type) :=
  (enterLog p b).map Observation.step ++ fieldLog .block p b b.start α

theorem blockHeader (e : Loaded l a) (z : DecoderImage a) (rest : Children Cpu)
    {n : Nat} {xs : Wire}
    (field : OnEE.word (incomingWire a.b (bytes a.initial.mem)) = some (n,xs)) :
    ∃ t, Route engine os.profile a.b (decodedChildren a rest)
      (blockLog os.profile a.b rest.Log) a.initial t ∧ BlockAt a t xs 127 ∧
      t.regs.rdx = (BitVec.ofNat 64 n) := by
  have size := word_size field
  rw [incoming_size] at size
  obtain ⟨hi,lo,wire,read,_⟩ := word_read field
  obtain ⟨s,init,h⟩ := enter e (decodedChildren a rest)
  rw [if_neg (Nat.not_lt.mpr size)] at h
  have input := whole e.geometry (bytes a.initial.mem)
  rw [wire] at input
  have live := input.preserved e.geometry (t := bytes s.mem) (fun v ok _ => h.slots.outside v ok)
  obtain ⟨t,run,r⟩ := readField .block e z rest h.exit.frame h.exit.live h.exit.sp
    h.exit.pc h.start h.stop h.flags live read
  have change := r.reply.changed
  refine ⟨_,init.append run,⟨r.exit h.exit,?_,live.moveWord e.geometry change,
    ?_,?_,?_,?_,?_,r.next⟩,r.result⟩
  · intro v ok
    exact (change.outside v ok).trans (h.slots.outside v ok)
  · exact (r.kept .rbx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.conn
  · exact (r.kept .r13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.limit
  · exact (r.kept .r14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.work
  · rw [change.word 0 (by cases os <;> decide) (by cases os <;> decide)]
    exact h.slots.value _ _ (by simp [initialSlots])
  · exact (congrArg Prod.fst r.ambient).trans h.flags

end Quic.OnEE.X86_64
