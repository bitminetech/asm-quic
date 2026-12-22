import Expected.QuicDeriveSecretX86Entry
import Proofs.QuicDeriveSecretX86Decode
import Proofs.QuicMessageHashX86Direction

namespace Quic.DeriveSecret.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.DeriveSecret.Registered
open Quic.MessageHash

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {link : LinkProfile} {base : Val} {s t u : Cpu} {a : Val}

theorem width_fits (off : Nat) (site : off ∈ x86Sites) : off + width off ≤ x86Image.length := by
  have both : ∀ i ∈ x86Sites, i + width i ≤ x86Image.length := by decide +kernel
  exact both off site

theorem fetch_image (base : Val) (s : Cpu) (off : Nat) (i : Instr)
    (loaded : readsImage s.mem.read base x86Image) (site : off ∈ x86Sites)
    (decoded : decode ((x86Image.drop off).take (width off)) = some i) :
    fetch base off s = some i := by
  have fit := width_fits off site
  have map : (List.range (width off)).map (fun j => UInt8.ofBitVec (s.mem.read (addr base (off + j)))) =
      (x86Image.drop off).take (width off) := by
    apply List.ext_getElem
    · simp only [List.length_map, List.length_range, List.length_take, List.length_drop]
      rw [Nat.min_eq_left (by omega)]
    · intro j hj hj'
      have jFit : j < width off := by simpa only [List.length_map, List.length_range] using hj
      have bound : off + j < x86Image.length := by omega
      simp only [List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
      change UInt8.ofBitVec (s.mem.read (base + BitVec.ofNat 64 (off + j))) = _
      rw [loaded _ bound]
  unfold fetch
  rw [map]
  exact decoded


theorem Path.trans {xs ys} (h : Path base s xs t) (g : Path base t ys u) :
    Path base s (xs ++ ys) u := by
  induction h with
  | done => exact g
  | next site pc live decoded _ ih => exact .next site pc live decoded (ih g)

theorem one {off : Nat} {i : Instr} (m : readsImage s.mem.read base x86Image)
    (site : off ∈ x86Sites) (pc : s.rip = offset base off) (live : s.ms = none)
    (d : decode ((x86Image.drop off).take (width off)) = some i) (h : step i s = t) :
    Path base s [observe s i] t :=
  h ▸ Path.next site pc live (fetch_image base s off i m site d) (.done _)

theorem slotNat {base : Val} {s : Cpu} (e : Entry link base s) {n : Nat}
    (fit : n ≤ 12) : (spillAddress s n).toNat = s.regs.rsp.toNat - 8*n := by
  have enough := e.stackLower
  have small : (BitVec.ofNat 64 (8*n)).toNat = 8*n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold spillAddress
  rw [BitVec.toNat_sub_of_le (by change (BitVec.ofNat 64 (8*n)).toNat ≤ s.regs.rsp.toNat; rw [small]; omega), small]

theorem slotByte {base : Val} {s : Cpu} (e : Entry link base s) {n j : Nat}
    (fit : n ≤ 12) (byte : j < 8) :
    (spillAddress s n + BitVec.ofNat 64 j).toNat = s.regs.rsp.toNat - 8*n + j := by
  have upper := e.stackUpper
  rw [offset_nat, slotNat e fit]
  rw [slotNat e fit]
  omega

theorem writeAway {base : Val} {s : Cpu} (e : Entry link base s) (m : Mem) (v a : Val)
    {n : Nat} (positive : 0 < n) (fit : n ≤ 12) (sep : outside a (s.regs.rsp.toNat - 96) 96) :
    (m.writeSize .q (spillAddress s n) v).read a = m.read a := by
  apply writeN_outside
  intro j hj eq
  change j < 8 at hj
  have h := congrArg BitVec.toNat eq
  have enough := e.stackLower
  rw [slotByte e fit hj] at h
  unfold outside at sep
  omega

theorem prologueAway {base : Val} {s : Cpu} (e : Entry link base s) (n : Nat)
    (fit : n ≤ 6) {a : Val} (sep : outside a (s.regs.rsp.toNat - 96) 96) :
    (spills s n).read a = s.mem.read a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold spills
    rw [writeAway e _ _ _ (by omega) (by omega) sep]
    exact ih (by omega)

private theorem separate_words {base : Val} {s : Cpu} (e : Entry link base s)
    {i k : Nat} (first : i ≤ 12) (second : k ≤ 12) (distinct : i ≠ k) :
    ∀ j < 8, ∀ q < 8,
      spillAddress s i + BitVec.ofNat 64 j ≠ spillAddress s k + BitVec.ofNat 64 q := by
  intro j hj q hq same
  have eq := congrArg BitVec.toNat same
  rw [slotByte e first hj, slotByte e second hq] at eq
  have lower := e.stackLower
  omega

theorem read_other_word {base : Val} {s : Cpu} (e : Entry link base s) (m : Mem)
    (v : Val) {i k : Nat} (first : i ≤ 12) (second : k ≤ 12) (distinct : i ≠ k) :
    (m.writeSize .q (spillAddress s k) v).readSize .q (spillAddress s i) =
      m.readSize .q (spillAddress s i) := by
  apply read_word_unchanged
  intro j hj
  exact writeN_outside m _ _ v 8 (separate_words e first second distinct j hj)

theorem savedWord {base : Val} {s : Cpu} (e : Entry link base s) (n : Nat) (room : n ≤ 6)
    {i : Nat} (used : i < n) :
    (spills s n).readSize .q (spillAddress s (i + 1)) = s.regs.get (spillRegister i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    unfold spills
    by_cases newest : i = n
    · subst i
      exact read_write_word _ _ _
    · rw [read_other_word e _ _ (by omega) (by omega) (by omega)]
      exact ih (by omega) (by omega)


theorem tlsNat (e : Entry link base s) {i : Nat} (hi : i < 8168) :
    (offset (tls s) i).toNat = (tls s).toNat + i :=
  offset_nat _ _ (by have := e.tlsEnd;omega)

theorem tlsAway (e : Entry link base s) {i : Nat} (hi : i < 8168) :
    stackFree s (offset (tls s) i) := by
  unfold stackFree outside
  rw [tlsNat e hi]
  have := e.separate
  have := e.stackLower
  omega

theorem imageLength : x86Image.length = 91 := by decide +kernel

theorem imageKept (e : Entry link base s)
    (f : ∀ a, stackFree s a → tlsFree s a → t.mem.read a = s.mem.read a) :
    readsImage t.mem.read base x86Image := by
  intro i hi
  have g := e.codeSeparate i (by rwa [imageLength] at hi)
  exact (f _ g.1 g.2).trans (e.code i hi)

end Quic.DeriveSecret.X86_64
