import Proofs.QuicInitialInstallArea
import Proofs.QuicInitialDeriveWindow

namespace Quic.InitialInstall
open Quic.HkdfExtract (Addr within atByte Stack inside plus)
open Quic.ExpandLabel (Reader Span collect collect_eq collect_size collect_split)
open Quic.InitialDerive (Side keys keysSize inStack)
open Quic.InstallKeys (Direction)
open Quic.DeriveKeys (slice subspan)

variable {lo addr : Addr} {n i depth count : Nat} {p : Args} {m t u : Reader} {done : List UInt8}

structure Prepared (lo : Addr) (n : Nat) (p : Args) (count : Nat)
    (m t : Reader) (addr : Addr) (done : List UInt8) : Prop where
  progress : Progress lo n p m t done
  keysAt : ∀ k : Side, collect t (atByte addr k.start) 48 = keys (input p count m).dcid k

theorem prepared (g : Buffers lo n p) (s : Stack lo n) (le : depth ≤ i) (fit : i+96 ≤ n)
    (ok : count ≤ 20) (same : ∀ a, ¬within lo n a → t a = m a)
    (post : Quic.InitialDerive.Post lo depth (child p (atByte lo i)) count t u) :
    Prepared lo n p count m u (atByte lo i) [] := by
  have bytes : Quic.InitialDerive.input (child p (atByte lo i)) count t = (input p count m).dcid := by
    have span : Span lo n (atByte p.cid 8) count :=
      slice g.cid (by decide) (by omega) (Nat.le_refl _)
    exact collect_eq (fun j hj => same _ (span.away hj))
  unfold Quic.InitialDerive.Post at post
  rw [bytes] at post
  constructor
  · apply beginFrame
    intro a off
    refine (post.frame a (subspan (by omega) off) ?_).trans (same a off)
    rw [Quic.InitialDerive.size]
    exact fun hit => off (inStack s fit a hit)
  · have h := post.bytes
    rw [Quic.InitialDerive.size] at h
    let x := (input p count m).dcid
    change collect u (atByte lo i) (48+48) = keys x .client ++ keys x .server at h
    rw [collect_split] at h
    have cut := congrArg (List.take 48) h
    rw [List.take_left' (collect_size _ _ _), List.take_left' (keysSize _ _)] at cut
    rw [cut,List.append_cancel_left_eq] at h
    intro k
    cases k with
    | client =>
      rw [show atByte (atByte lo i) Side.client.start = atByte lo i from BitVec.add_zero _]
      exact cut
    | server => exact h

theorem Prepared.source (h : Prepared lo n p count m t addr done) (d : Direction) :
    collect t (atByte addr (side (role p m) d).start) 48 = material (input p count m) d :=
  h.keysAt _

theorem Prepared.keep (h : Prepared lo n p count m t (atByte lo i) done)
    (g : Buffers lo n p) (s : Stack lo n) (fit : i+96 ≤ n) (len : done.length ≤ 96)
    (off : ∀ a, ¬within lo n a → u a = t a)
    (stay : ∀ a, within (atByte lo i) 96 a → u a = t a) :
    Prepared lo n p count m u (atByte lo i) done := by
  refine ⟨⟨?_,fun a far outside => (off _ far).trans (h.progress.frame a far outside)⟩,?_⟩
  · refine Eq.trans (collect_eq ?_) h.progress.committed
    intro j hj
    exact off _ (g.out.away (by omega))
  · intro k
    refine Eq.trans (collect_eq ?_) (h.keysAt k)
    intro j hj
    have b := g.childArea (depth:=0) s (Nat.zero_le _) fit
    apply stay
    apply b.half (k:=k)
    apply inside _ hj
    exact (slice b.output (i:=k.start) (by cases k <;> decide) (by cases k <;> decide) (Nat.le_refl _)).bound

end Quic.InitialInstall
