import Proofs.QuicOnClientHelloARM64BlockCompare

namespace Quic.OnClientHello.ARM64
open Quic.Baseline Quic.OnClientHello.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

open Quic.TPRead (Wire)

open Quic.OnEE (word_read)

variable {cur mask : Address} {xs ys : Wire}

def blockReadLog (p : Profile) (b : Buffers) (cur : Address) (α : Type) :=
  (blockGuardLog b).map Observation.step ++ fieldLog .block p b cur α

theorem readBlock (e : Loaded l a) (z : DecoderImage a) (rest : Children Arm64.State)
    (startAt : PrefixAt a s cur mask xs 564) {n : Nat}
    (size : OnEE.word xs = some (n,ys)) :
    ∃ t, Route engine os.profile a.b (decodedChildren a rest)
      (blockReadLog os.profile a.b cur rest.Log) s t ∧
      PrefixAt a t (cur+2) mask ys 644 ∧
      reg t 1 = (BitVec.ofNat 64 n) := by
  have enough := word_size size
  obtain ⟨hi,lo,wire,read,_⟩ := word_read size
  obtain ⟨u,guard,h⟩ := blockGuard e (decodedChildren a rest) startAt
  rw [if_neg (Nat.not_lt.mpr enough)] at h
  have live := h.tail
  rw [wire] at live
  obtain ⟨t,run,r⟩ := readField .block e z rest
    h.exit.frame h.exit.live h.exit.sp h.exit.pc h.next live read
  have change := r.reply.changed
  refine ⟨_,guard.append run,⟨r.exit h.exit,?_,live.moveWord e.geometry change,
    ?_,?_,?_,?_,?_,?_,?_,?_,r.next⟩,r.result⟩
  · intro v ok
    exact (change.outside v ok).trans (h.outside v ok)
  · exact (r.kept 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.conn
  · exact (r.kept 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.limit
  · exact (r.kept 28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.work
  · exact (r.kept 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.tls
  · exact (r.kept 27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.base
  · exact (r.kept 24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.key
  · exact (r.kept 26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.group
  · exact (r.kept 23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.flags

def checkBlockLog (p : Profile) (b : Buffers) (cur : Address) (α : Type) (xs : Wire) :
    List (Observation (Sum (List Rd16.TraceEvent) α)) :=
  match OnEE.word xs with
  | none => (blockGuardLog b).map Observation.step
  | some _ => blockReadLog p b cur α ++ (blockCompareLog b).map Observation.step

def BlockResult (a : Invocation os) (t : Arm64.State) (cur mask : Address) :
    Option Wire → Prop
  | none => PrefixFailure a t 306
  | some exts => PrefixAt a t (cur+2) mask exts 656

theorem checkBlock (e : Loaded l a) (z : DecoderImage a) (rest : Children Arm64.State)
    (h : PrefixAt a s cur mask xs 564) :
    ∃ t, Route engine os.profile a.b (decodedChildren a rest)
      (checkBlockLog os.profile a.b cur rest.Log xs) s t ∧
      BlockResult a t cur mask (exactList OnEE.word xs) := by
  cases size : OnEE.word xs with
  | none =>
    have short : xs.length < 2 := by
      match xs with
      | [] | [_] => simp
      | _::_::_ => contradiction
    obtain ⟨t,run,done⟩ := blockGuard e (decodedChildren a rest) h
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

end Quic.OnClientHello.ARM64
