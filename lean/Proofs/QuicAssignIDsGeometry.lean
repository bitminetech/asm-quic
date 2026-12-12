import Expected.QuicAssignIDsBaseline

namespace Quic.AssignIDs

set_option maxRecDepth 4096

open Baseline

theorem addressNat {b : Address} {n : Nat} (h : b.toNat + n < 2^64) :
    (address b n).toNat = b.toNat + n := by
  simp only [address, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show n < 2^64 by omega), Nat.mod_eq_of_lt h]

theorem address_add (b : Address) (m n : Nat) :
    address (address b m) n = address b (m+n) := by
  simp [address, BitVec.ofNat_add, BitVec.add_assoc]

theorem connEnd {b : Layout} {s : Input} (h : WellFormed b s) :
    b.connOffset + connectionSize ≤ b.streamOffset := by
  unfold Layout.connOffset Layout.streamOffset connectionSize
  have := h.connectionIn
  omega

theorem connIn {b : Layout} {s : Input} (h : WellFormed b s) :
    b.connOffset + connectionSize ≤ b.extent := by
  have := connEnd h
  have := h.tableIn
  have := h.heapIn
  omega

theorem streamEnd {b : Layout} {s : Input} (h : WellFormed b s) {slot : Nat}
    (hs : slot < b.streamCount) :
    b.streamOffset + slot * streamSize + streamSize ≤ b.extent := by
  have ht := h.tableIn
  have hh := h.heapIn
  unfold streamSize at *
  omega

theorem headerIn {b : Layout} {s : Input} (h : WellFormed b s) : headerSize ≤ b.extent := by
  have hc := connIn h
  unfold Layout.connOffset at hc
  omega

theorem fitsOffset {b : Layout} {s : Input} (h : WellFormed b s) {off n : Nat}
    (hn : 0 < n) (extent : off + n ≤ b.extent) :
    Fits b.stateRegion (address b.state off) n := by
  have bound : b.state.toNat + b.extent ≤ 2^64 := h.bValid
  change b.state.toNat ≤ _ ∧ _ + n ≤ b.state.toNat + b.extent
  rw [addressNat (show b.state.toNat + off < 2^64 by omega)]
  omega

theorem fitsConn {b : Layout} {s : Input} (h : WellFormed b s) {off : Nat}
    (word : off + 8 ≤ connectionSize) : Fits b.stateRegion (address b.conn off) 8 := by
  have ht := connIn h
  unfold Layout.conn
  rw [address_add]
  exact fitsOffset h (by decide) (by omega)

theorem fitsStream {b : Layout} {s : Input} (h : WellFormed b s) {slot off : Nat}
    (hs : slot < b.streamCount) (word : off + 8 ≤ streamSize) :
    Fits b.stateRegion (address (b.stream slot) off) 8 := by
  have ht := streamEnd h hs
  unfold Layout.stream
  rw [address_add]
  exact fitsOffset h (by decide) (by omega)

theorem containsByte {r : Region} {a : Address} {n j : Nat} (h : Fits r a n)
    (hr : r.Valid) (hj : j < n) : r.Contains (address a j) := by
  obtain ⟨hl, hh⟩ := h
  unfold Region.Valid at hr
  have bound : a.toNat + j < 2^64 := by omega
  unfold Region.Contains
  rw [addressNat bound]
  omega

theorem noAlias {r s : Region} {a b : Address} {n m i j : Nat}
    (hr : r.Valid) (hs : s.Valid) (apart : r.Disjoint s)
    (ha : Fits r a n) (hb : Fits s b m) (hi : i < n) (hj : j < m) :
    address a i ≠ address b j := by
  intro he
  have one := containsByte ha hr hi
  have two := containsByte hb hs hj
  rw [he] at one
  exact apart _ one two

theorem apartAtOffsets {b : Layout} {s : Input} (h : WellFormed b s)
    {a c : Nat} (afit : a + 8 ≤ b.extent) (cfit : c + 8 ≤ b.extent)
    (separated : a + 8 ≤ c ∨ c + 8 ≤ a) {i j : Nat} (hi : i < 8) (hj : j < 8) :
    address (address b.state a) i ≠ address (address b.state c) j := by
  have bound : b.state.toNat + b.extent ≤ 2^64 := h.bValid
  rw [address_add, address_add]
  intro he
  have hn := congrArg BitVec.toNat he
  rw [addressNat (by omega), addressNat (by omega)] at hn
  omega

theorem streamNonzero {b : Layout} {s : Input} (h : WellFormed b s) {slot : Nat}
    (inTable : slot < b.streamCount) : b.stream slot ≠ 0 := by
  have hend := streamEnd h inTable
  have htop : b.state.toNat + b.extent ≤ 2^64 := h.bValid
  have hstride : 0 < streamSize := by decide
  have ht : 0 < b.streamOffset := by unfold Layout.streamOffset headerSize; omega
  intro bad
  have hn := congrArg BitVec.toNat bad
  change (address b.state (b.streamOffset + slot * streamSize)).toNat = 0 at hn
  rw [addressNat (by omega)] at hn
  omega

theorem readFits {p : Quic.Put24.Contract.Profile} (l : Quic.Put24.Contract.Load p) (sp : Address)
    {b : Layout} {input : Input} (h : WellFormed b input) {a : Address}
    (ha : a ∈ readAddresses (publicKey l sp b input)) :
    Fits b.stateRegion a 8 ∨ Fits b.offsetRegion a 8 := by
  change a ∈ [b.offset, address b.state streamTableOffset, b.openedWord,
    address b.conn roleOffset, address b.conn peerLimitOffset, address b.conn headOffset] ++ _ at ha
  rcases List.mem_append.mp ha with fixed | links
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at fixed
    rcases fixed with rfl | rfl | rfl | rfl | rfl | rfl
    · right
      exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    · have he := headerIn h
      left
      apply fitsOffset h (by decide)
      unfold streamTableOffset headerSize at *
      omega
    · exact .inl (fitsConn h (off := openedOffset) (by decide))
    · exact .inl (fitsConn h (off := roleOffset) (by decide))
    · exact .inl (fitsConn h (off := peerLimitOffset) (by decide))
    · exact .inl (fitsConn h (off := headOffset) (by decide))
  · obtain ⟨row, inLinks, addressIn⟩ := List.mem_flatMap.mp links
    obtain ⟨stream, member, eq⟩ := List.mem_map.mp inLinks
    rcases eq.symm with rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at addressIn
    have inTable := h.slots stream member
    rcases addressIn with rfl | rfl
    · exact .inl (fitsStream h inTable (off := idOffset) (by decide))
    · exact .inl (fitsStream h inTable (off := nextOffset) (by decide))

theorem writeFits {p : Quic.Put24.Contract.Profile} (l : Quic.Put24.Contract.Load p) (sp : Address)
    {b : Layout} {input : Input} (h : WellFormed b input) {a : Address}
    (ha : a ∈ writeAddresses (publicKey l sp b input)) : Fits b.stateRegion a 8 := by
  rcases List.mem_cons.mp ha with rfl | member
  · exact fitsConn h (off := openedOffset) (by decide)
  · obtain ⟨row, inLinks, addressIn⟩ := List.mem_filterMap.mp member
    obtain ⟨stream, belongs, eq⟩ := List.mem_map.mp inLinks
    rcases eq.symm with rfl
    change (if stream.id.isNone then some (b.idWord stream.slot) else none) = some a at addressIn
    split at addressIn
    · obtain rfl := Option.some.inj addressIn
      exact fitsStream h (h.slots stream belongs) (off := idOffset) (by decide)
    · contradiction

theorem connWordApart {b : Layout} {s : Input} (h : WellFormed b s)
    {u v : Nat} (hu : u + 8 ≤ connectionSize) (hv : v + 8 ≤ connectionSize)
    (separate : u + 8 ≤ v ∨ v + 8 ≤ u) {i j : Nat} (hi : i < 8) (hj : j < 8) :
    address (address b.conn u) i ≠ address (address b.conn v) j := by
  have hc := connIn h
  unfold Layout.conn
  rw [address_add b.state b.connOffset u, address_add b.state b.connOffset v]
  exact apartAtOffsets h (by omega) (by omega) (by omega) hi hj

theorem connStreamApart {b : Layout} {s : Input} (h : WellFormed b s)
    {slot co so : Nat} (hs : slot < b.streamCount) (hc : co + 8 ≤ connectionSize)
    (hw : so + 8 ≤ streamSize) {i j : Nat} (hi : i < 8) (hj : j < 8) :
    address (address b.conn co) i ≠ address (address (b.stream slot) so) j := by
  have sep := connEnd h
  have ce := connIn h
  have se := streamEnd h hs
  unfold Layout.conn Layout.stream
  rw [address_add b.state b.connOffset co, address_add b.state (b.streamOffset + slot * streamSize) so]
  exact apartAtOffsets h (by omega) (by omega) (.inl (by omega)) hi hj

theorem streamsApart {b : Layout} {s : Input} (h : WellFormed b s)
    {a c u v : Nat} (ha : a < b.streamCount) (hc : c < b.streamCount)
    (hu : u + 8 ≤ streamSize) (hv : v + 8 ≤ streamSize)
    (apart : a ≠ c ∨ u + 8 ≤ v ∨ v + 8 ≤ u)
    {i j : Nat} (hi : i < 8) (hj : j < 8) :
    address (address (b.stream a) u) i ≠ address (address (b.stream c) v) j := by
  have ae := streamEnd h ha
  have ce := streamEnd h hc
  unfold Layout.stream
  rw [address_add b.state (b.streamOffset + a * streamSize) u,
    address_add b.state (b.streamOffset + c * streamSize) v]
  apply apartAtOffsets h (by omega) (by omega) _ hi hj
  simp only [streamSize] at hu hv ⊢
  omega

end Quic.AssignIDs
