import Expected.QuicTPIntX86_64Fetch

namespace Quic.TPInt.X86_64

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

private theorem everySite :
    ∀ i : Fin sites.length, let site := sites[i.val]
      decode (bytes.drop site.offset) = some site.decoded := by decide +kernel

theorem fetch_equal : FetchExpected := by
  refine ⟨rfl, rfl, everySite, ?_⟩
  intro base s i image ip
  unfold fetch
  rw [image, ip, show base + BitVec.ofNat 64 sites[i.val].offset - base =
    BitVec.ofNat 64 sites[i.val].offset by bv_omega]
  have h : sites[i.val].offset < 2^64 := by
    have all : ∀ j : Fin sites.length, sites[j.val].offset < 2^64 := by decide +kernel
    exact all i
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  exact everySite i

end Quic.TPInt.X86_64
