import Proofs.QuicOnClientHelloX86BlockCompare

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

variable {cur mask : Address} {xs ys : Wire}

def blockReadLog (p : Profile) (b : Buffers) (cur : Address) (α : Type) :=
  (blockGuardLog b).map Observation.step ++ fieldLog .block p b cur α

theorem readBlock (e : Loaded l a) (z : DecoderImage a) (rest : Children Cpu)
    (startAt : PrefixAt a s cur mask xs 697) {n : Nat}
    (size : OnEE.word xs = some (n,ys)) :
    ∃ t, Route engine os.profile a.b (decodedChildren a rest)
      (blockReadLog os.profile a.b cur rest.Log) s t ∧
      PrefixAt a t (cur+2) mask ys 805 ∧
      t.regs.rdx = (BitVec.ofNat 64 n) := by
  have enough := word_size size
  obtain ⟨hi,lo,wire,read,_⟩ := word_read size
  obtain ⟨u,guard,h,start,_⟩ := blockGuard e (decodedChildren a rest) startAt
  rw [if_neg (Nat.not_lt.mpr enough)] at h
  have live := h.tail
  rw [wire] at live
  obtain ⟨t,run,r⟩ := readField .block e z rest
    h.exit.frame h.exit.live h.exit.sp h.exit.pc start h.direction live read
  have change := r.reply.changed
  refine ⟨_,guard.append run,⟨r.exit h.exit,?_,live.moveWord e.geometry change,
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

def checkBlockLog (p : Profile) (b : Buffers) (cur : Address) (α : Type) (xs : Wire) :
    List (Observation (Sum (List Rd16.TraceEvent) α)) :=
  match OnEE.word xs with
  | none => (blockGuardLog b).map Observation.step
  | some _ => blockReadLog p b cur α ++ (blockCompareLog b).map Observation.step

def BlockResult (a : Invocation os) (t : Cpu) (cur mask : Address) :
    Option Wire → Prop
  | none => PrefixFailure a t 306
  | some exts => PrefixAt a t (cur+2) mask exts 820

theorem checkBlock (e : Loaded l a) (z : DecoderImage a) (rest : Children Cpu)
    (h : PrefixAt a s cur mask xs 697) :
    ∃ t, Route engine os.profile a.b (decodedChildren a rest)
      (checkBlockLog os.profile a.b cur rest.Log xs) s t ∧
      BlockResult a t cur mask (exactList OnEE.word xs) := by
  cases size : OnEE.word xs with
  | none =>
    have short : xs.length < 2 := by
      match xs with
      | [] | [_] => simp
      | _::_::_ => contradiction
    obtain ⟨t,run,done,_,_⟩ := blockGuard e (decodedChildren a rest) h
    rw [if_pos short] at done
    have fail : exactList OnEE.word xs = none := by simp [exactList,size]
    simp only [checkBlockLog,size,fail,BlockResult]
    exact ⟨_,run,Or.inl rfl,done.exit,done.outside⟩
  | some pair =>
    obtain ⟨n,tail⟩ := pair
    obtain ⟨_,_,_,_,bound⟩ := word_read size
    obtain ⟨u,pre,ready,value⟩ := readBlock e z rest h size
    obtain ⟨t,cmp,done⟩ := compareLength e (decodedChildren a rest) ready value bound
    by_cases eq : n = tail.length
    · rw [if_pos eq] at done
      have good : exactList OnEE.word xs = some tail := by simp [exactList,size,guard,eq]
      simp only [checkBlockLog,size,good,BlockResult]
      exact ⟨_,pre.append cmp,done⟩
    · rw [if_neg eq] at done
      have fail : exactList OnEE.word xs = none := by simp [exactList,size,guard,eq]
      simp only [checkBlockLog,size,fail,BlockResult]
      exact ⟨_,pre.append cmp,Or.inl rfl,done.exit,done.outside⟩

end Quic.OnClientHello.X86_64
