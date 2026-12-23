import Proofs.QuicInitialInstallPrepared

namespace Quic.InitialInstall
open Quic.HkdfExtract (Addr within atByte Stack inside plus)
open Quic.ExpandLabel (Reader Span collect collect_eq collect_size)
open Quic.InitialDerive (Side keys keysSize inStack sideBound)
open Quic.InstallKeys (Direction)
open Quic.DeriveKeys (slice subspan pos)
variable {lo addr : Addr} {n i count : Nat} {p : Args} {m t u : Reader} {done : List UInt8}

def dest (p : Args) (d : Direction) := atByte (record p) d.start
def fromKey (addr role : Addr) (d : Direction) := atByte addr (side role d).start

theorem Buffers.target (g : Buffers lo n p) (d : Direction) : Span lo n (dest p d) 48 :=
  slice g.space (by cases d <;> decide) (by cases d <;> decide) (Nat.le_refl _)

theorem Buffers.keys (g : Buffers lo n p) (d : Direction) {a : Addr}
    (hit : within (dest p d) 48 a) : within (p.conn+616) 96 a := by
  have eq : output p = p.conn+616 := by
    change p.conn+344+272 = _
    rw [BitVec.add_assoc];rfl
  rw [← eq]
  exact g.part d hit

theorem Buffers.aligned (g : Buffers lo n p) (al : p.conn.toNat%8 = 0) (d : Direction) :
    (dest p d).toNat%8 = 0 := by
  have a := pos g.space.bound (i:=d.start) (by cases d <;> decide)
  have b : (record p).toNat = p.conn.toNat+344 := pos g.bound (by decide)
  rw [dest,a,b]
  cases d <;> simp only [Direction.start] <;> omega

theorem keySpan (s : Stack lo n) (fit : i+96 ≤ n) (r : Addr) (d : Direction) :
    (fromKey (atByte lo i) r d).toNat + 48 ≤ 2^64 ∧
    ∀ a, within (fromKey (atByte lo i) r d) 48 a → within (atByte lo i) 96 a := by
  have le := sideBound (side r d)
  have b := s.segment (i:=i) (j:=96) (by omega) fit
  unfold fromKey
  rw [pos b (by omega)]
  refine ⟨by omega,?_⟩
  intro a hit
  rw [within,pos b (by omega)] at hit
  unfold within;omega

theorem keyAligned (s : Stack lo n) (fit : i+96 ≤ n) (al : i%8 = 0) (r : Addr) (d : Direction) :
    (fromKey (atByte lo i) r d).toNat%8 = 0 := by
  unfold fromKey
  rw [plus]
  apply s.mod8
  · have := sideBound (side r d);omega
  · cases side r d <;> simp only [Side.start] <;> omega

theorem Prepared.transfer (h : Prepared lo n p count m t (atByte lo i) done)
    (g : Buffers lo n p) (s : Stack lo n) (fit : i+96 ≤ n)
    (d : Direction) (atPos : 272 + done.length = d.start)
    (copied : ∀ j < 48, u (atByte (dest p d) j) = t (atByte (fromKey (atByte lo i) (role p m) d) j))
    (same : ∀ a, ¬within (dest p d) 48 a → u a = t a) :
    Prepared lo n p count m u (atByte lo i) (done ++ material (input p count m) d) := by
  refine ⟨h.progress.append g d atPos ((collect_eq copied).trans (h.source d)) same,?_⟩
  intro k
  refine Eq.trans (collect_eq ?_) (h.keysAt k)
  intro j hj
  apply same
  intro hit
  apply (g.target d).apart _ hit
  rw [plus,plus]
  have := sideBound k
  exact s.absolute (i:=i+(k.start+j)) (by omega)

end Quic.InitialInstall
