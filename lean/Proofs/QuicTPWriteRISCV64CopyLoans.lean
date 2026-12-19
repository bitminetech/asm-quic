import Proofs.QuicTPWriteRISCV64CopyArea

noncomputable section
namespace Quic.TPWrite.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Baseline (Region)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load)
open Quic.TPWrite.Registered
open Quic.TPInt.RISCV64.RegisteredTarget (body width writer)
open EthLib.Networking.Quic (Varint)

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : Fin 6} {key v : Varint}

open Quic.TPInt.RISCV64
open Quic.HeapAlloc.Registered (inside_offset offset_nat)
open Quic.StreamFree.Registered (submem subvalid subinside)
variable {c : CopyMaterial} {i j : Nat}

theorem CopyArea.byteLoan (h : CopyArea a c) (e : Loaded l a) (live : Holds a c s) :
    ByteLoans a (copyByteData c) (keepSource a c) s := by
  have len := h.bound
  refine ⟨by simp only [copyByteData,List.length_drop];omega,?_⟩
  intro n hn
  simp only [copyByteData,List.length_drop] at hn
  have hit : 8 * copyWords c + n < c.wire.length := by omega
  have rs := inside_offset (h.sourceValid e) (d := 8 * copyWords c + n) (w := 1) hit (by decide)
  dsimp only [byteLoopData,copyByteData]
  rw [BitVec.add_assoc,BitVec.add_assoc,← BitVec.ofNat_add]
  refine ⟨⟨by decide,Nat.mod_one _,.inr (.inr (.inr
    (Geometry.inStack (subinside h.source rs))))⟩,h.write e hit,h.physical _ hit,
    fun _ hp => h.free e hit hp,?_⟩
  intro t eq
  have bytes := h.agree e live eq _ hit
  unfold mappedRead
  rw [bytes]
  have valid : n < (c.wire.drop (8 * copyWords c)).length := by simp; omega
  rw [getElem!_pos (c.wire.drop (8 * copyWords c)) n valid,List.getElem_drop]
  rfl

theorem CopyArea.words (h : CopyArea a c) (e : Loaded l a) (hi : i < copyWords c) :
    LocalWord a.b (c.pointers.dst + BitVec.ofNat 64 (8 * i)) ∧
    LocalWord a.b (c.pointers.src + BitVec.ofNat 64 (8 * i)) := by
  obtain ⟨d,s⟩ := copyAligned _ (copyEven hi)
  have := copyBound c
  have fit : 8 * i+8 ≤ c.wire.length := by omega
  have detail (p : Address) (place : inside (a.b.scratch .linuxRV) p c.wire.length)
      (al : p.toNat % 8 = 0) : LocalWord a.b (p + BitVec.ofNat 64 (8 * i)) := by
    have valid := subvalid e.geometry.scratch place
    have off := offset_nat valid (d := 8 * i) (w := 8) fit (by decide)
    change (p + BitVec.ofNat 64 (8 * i)).toNat = p.toNat + 8 * i at off
    exact ⟨by rw [off];omega,subinside place (inside_offset valid fit (by decide))⟩
  exact ⟨detail _ h.target d,detail _ h.source s⟩

theorem CopyArea.contiguous (h : CopyArea a c) (e : Loaded l a)
    (i : Nat) (hi : i < copyWords c) (j : Nat) (hj : j < 8) :
    c.physical (8 * i+j) = c.physical (8 * i) + BitVec.ofNat 64 j := by
  have := copyBound c
  rw [h.physical _ (by omega),h.physical _ (by omega),BitVec.ofNat_add,← BitVec.add_assoc]
  exact e.writeLinear _ _ (h.words e hi).1.write _ hj

theorem CopyArea.wordLoan (h : CopyArea a c) (e : Loaded l a) (live : Holds a c s)
    (al : copyMask c.pointers = 0) :
    WordLoans a (copyWordData c) (keepSource a c) s := by
  have len := h.bound
  have count := copyBound c
  refine ⟨by simp only [copyWordData,List.length_map,List.length_range];omega,?_,?_⟩
  · simp only [copyWordData,copyWords,if_pos al]
    omega
  intro i hi
  simp only [copyWordData,List.length_map,List.length_range] at hi
  obtain ⟨d,r⟩ := h.words e hi
  refine ⟨r,d,h.physical _ (by change 8 * i < c.wire.length;omega),?_,?_⟩
  · intro p hp j hj
    exact (h.contiguous e i hi j hj) ▸ h.free e (i := 8 * i+j) (by omega) hp
  intro t eq
  have index : i < ((List.range (copyWords c)).map c.words).length := by simpa using hi
  dsimp only [copyWordData,wordLoopData,arguments]
  rw [getElem!_pos ((List.range (copyWords c)).map c.words) i index,List.getElem_map,List.getElem_range]
  apply TPInt.RISCV64.mappedWord
  intro j hj
  have hit : 8 * i+j < c.wire.length := by omega
  change (t.mem[(a.physical (c.pointers.src + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j)).toNat]?).getD 0 = _
  rw [BitVec.add_assoc,← BitVec.ofNat_add,h.agree e live eq _ hit,h.represented i hi j hj,
    getElem!_pos c.wire _ hit]
  rfl

end Quic.TPWrite.RISCV64
