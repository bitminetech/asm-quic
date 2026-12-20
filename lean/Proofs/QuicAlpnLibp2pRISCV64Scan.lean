import Proofs.QuicAlpnLibp2pRISCV64Length
import Proofs.QuicAlpnLibp2pRISCV64Compare
import Proofs.QuicAlpnLibp2pRISCV64Advance

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

noncomputable section
namespace Quic.AlpnLibp2p.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Baseline Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)

theorem slice_drop (read : Word → BitVec 8) (base : Word) (n k : Nat) :
    (slice read base n).drop k = slice read (address base k) (n-k) := by
  induction k generalizing base n with
  | zero => simp [address]
  | succ k ih =>
    cases n with
    | zero => simp [slice]
    | succ n =>
      simp only [slice, List.drop_succ_cons, Nat.succ_sub_succ_eq_sub]
      rw [ih]
      congr 1
      simp only [address, Nat.succ_eq_add_one, BitVec.ofNat_add]
      bv_omega

theorem slice_take (read : Word → BitVec 8) (base : Word) (n k : Nat) (h : k ≤ n) :
    (slice read base n).take k = slice read base k := by
  induction k generalizing base n with
  | zero => simp [slice]
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [slice, List.take_succ_cons]
      rw [ih _ _ (by omega)]

def flag (b : Bool) : Word := if b then 1 else 0

theorem castPrefix {l : Load .linuxRV} {s : State} {i j : Nat} (eq : i = j) (c : Cursor l s i) :
    Prefix c (eq ▸ c) [] := by subst j; exact ⟨fun h => h⟩

theorem scanRun {l : Load .linuxRV} {s : State} (h : Loaded l s)
    (fuel off n : Nat) (acc : Bool) (hn : 0 < n) (hf : n ≤ fuel) (small : n < 2^64)
    (c : Cursor l s 38) (cur : Input c off n acc) (fit : off+n ≤ (key l s).extent) :
    let bytes := slice (view s s.cpu).byteAt (address (key l s).span off) n
    ∃ t, Steps l.actualEntry (callReturn l) c.state (scanTrace (key l s) fuel off bytes) t ∧
      Done l s s.cpu t (flag (((scan fuel bytes).map (acc || ·)).getD false)) := by
  induction fuel generalizing off n acc c with
  | zero => omega
  | succ fuel ih =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
    let p := key l s
    let r := (view s s.cpu).byteAt
    let size := UInt8.ofBitVec (r (address p.span off))
    let rest := slice r (address p.span (off+1)) n
    have bs : slice r (address p.span off) (n+1) = size :: rest := by
      simp only [slice]
      have eq : UInt8.ofNat (r (address p.span off)).toNat = size := by
        apply UInt8.toBitVec_inj.mp
        exact BitVec.ofNat_toNat _ _
      rw [eq]
      simp [rest, address, BitVec.ofNat_add, BitVec.add_assoc]
    change ∃ t, Steps l.actualEntry (callReturn l) c.state
      (scanTrace p (fuel+1) off (slice r (address p.span off) (n+1))) t ∧
      Done l s s.cpu t (flag (((scan (fuel+1) (slice r (address p.span off) (n+1))).map (acc || ·)).getD false))
    rw [bs]
    obtain ⟨len⟩ := lengthChecked h c off n acc cur (by omega) small
    change Length c off n acc size at len
    have le : rest.length = n := sliceLength _ _ _
    by_cases valid : 1 ≤ size.toNat ∧ size.toNat ≤ n
    · let matched := rest.take size.toNat == protocol
      have cmp : ∃ u : Cursor l s 132,
          Prefix len.cursor u (if size == 6 then compareName p (off+1) 0 (rest.take 6) protocol else []) ∧
          Input u (off+1) n (acc || matched) ∧ G.a4.get u.cpu = BitVec.ofNat 64 size.toNat := by
        obtain ⟨inpt, sz⟩ := len.accepted valid
        by_cases six : size = 6
        · have sixBEq : (size == 6) = true := beq_iff_eq.mpr six
          have dest : scanDestination n size = 58 := by simp only [scanDestination, if_pos valid, sixBEq, if_true]
          let start : Cursor l s 58 := dest ▸ len.cursor
          have input : Input start (off+1) n acc := by simpa [start, dest] using inpt
          obtain ⟨u, trace, input, value⟩ := compareRun h 0 (by decide) start (off+1) n acc input
            (by have v := valid.2; rw [six] at v; change 6 ≤ n at v; omega)
          have r6 : rest.take 6 = slice r (address p.span (off+1)) 6 :=
            slice_take _ _ _ _ (by rw [six] at valid; exact valid.2)
          refine ⟨u, ?_, ?_, ?_⟩
          · simpa [sixBEq, r6, r, p] using (castPrefix dest len.cursor).trans trace
          · simpa [matched, six, r6, r] using input
          · exact value.trans (by simpa [start, dest] using sz)
        · have dest : scanDestination n size = 132 := by simp [scanDestination, valid, six]
          let u : Cursor l s 132 := dest ▸ len.cursor
          have noMatch : matched = false := by
            apply Bool.eq_false_iff.mpr
            intro hit
            have counts := congrArg List.length (beq_iff_eq.mp hit)
            have sixNat : size.toNat = 6 := by simpa [le, Nat.min_eq_left valid.2, protocol] using counts
            exact six (UInt8.toNat_inj.mp sixNat)
          refine ⟨u, by simpa [six] using castPrefix dest len.cursor, ?_, ?_⟩
          · simpa [noMatch, u, dest] using inpt
          · simpa [u, dest] using sz
      obtain ⟨u, cmp, inpt, amt⟩ := cmp
      have advanced := advance h u inpt amt valid.2 (by omega)
      have zm : size ≠ 0 := by intro eq; simp [eq] at valid
      have fitN : ¬n < size.toNat := by omega
      have good : 1 ≤ size.toNat ∧ size.toNat ≤ rest.length := by simpa [le] using valid
      by_cases last : size.toNat = n
      · obtain ⟨v', adv', curV'⟩ := advanced
        have dst : (if size.toNat = n then 138 else 38) = 138 := if_pos last
        let v := dst ▸ v'
        have adv := adv'.castTarget dst
        have curV := (Input.castCursor dst v' (acc || matched)).mpr curV'
        let w := v.branchStage 2 142 true
        have jp : Prefix v w [event p 43] :=
          Cursor.jump v h (by decide +kernel) 2 142 (by decide +kernel) 4 (displace _ _ _ _ rfl) rfl
        have wOut : G.a2.get w.cpu = p.output := by simpa [w, v, p] using curV.out
        have wMem : w.cpu.mem = s.cpu.mem := by simpa [w, v] using curV.mem
        have wValue : G.a7.get w.cpu = flag (acc || matched) := by simpa [w, v, flag] using curV.found
        obtain ⟨t, suffix, facts⟩ := finishes h w _ wOut wValue
        have frontPath := len.path.trans (cmp.trans (adv.trans jp))
        have result := frontPath.steps suffix
        have empty : rest.drop size.toNat = [] := List.drop_eq_nil_of_le (by omega)
        refine ⟨t, ?_, facts.status, facts.returnPC, facts.frame, facts.kept, ?_⟩
        · simpa [scanTrace, zm, le, last, lengthEvents, fitN, sites, List.append_assoc] using result
        · simpa [scan, good, empty, matched, patchWordMem wMem] using facts.memory
      · obtain ⟨v', adv', curV'⟩ := advanced
        have dst : (if size.toNat = n then 138 else 38) = 38 := if_neg last
        let v := dst ▸ v'
        have adv := adv'.castTarget dst
        have curV := (Input.castCursor dst v' (acc || matched)).mpr curV'
        obtain ⟨t, suffix, facts⟩ := ih (off+1+size.toNat) (n-size.toNat) (acc || matched)
          (by omega) (by omega) (by omega) v curV (by omega)
        have eq : rest.drop size.toNat = slice r (address p.span (off+1+size.toNat)) (n-size.toNat) := by
          simpa [rest, addOffset] using slice_drop r (address p.span (off+1)) n size.toNat
        let frontPath := len.path.trans (cmp.trans adv)
        have result := frontPath.steps suffix
        refine ⟨t, ?_, facts.status, facts.returnPC, facts.frame, facts.kept, ?_⟩
        · simpa [scanTrace, zm, le, last, lengthEvents, fitN, sites, List.append_assoc, eq, r, p] using result
        · simpa [scan, good, eq, Option.map_map, Function.comp_def, Bool.or_assoc, matched, r, p] using facts.memory
    · have dest : scanDestination n size = 140 := by simp [scanDestination, valid]
      let stop : Cursor l s 140 := dest ▸ len.cursor
      obtain ⟨t, suffix, facts⟩ := rejects h stop (by simpa [stop, dest] using len.out)
      have endPath : Prefix c stop (lengthEvents p off n size) := by simpa [stop, p] using len.path.castTarget dest
      have mem : stop.cpu.mem = s.cpu.mem := by simpa [stop, dest] using len.memory
      have result := endPath.steps suffix
      have malformed : ¬ (1 ≤ size.toNat ∧ size.toNat ≤ rest.length) := by simpa [le] using valid
      refine ⟨t, ?_, facts.status, facts.returnPC, facts.frame, facts.kept, ?_⟩
      · by_cases z : size = 0
        · simpa [scanTrace, lengthEvents, z] using result
        · have pos : 1 ≤ size.toNat := by
            have nz : size.toNat ≠ 0 := by simpa [← UInt8.toNat_inj] using z
            omega
          have over : n < size.toNat := by omega
          simpa [scanTrace, lengthEvents, z, le, over, List.append_assoc] using result
      · simpa [scan, malformed, flag, patchWordMem mem] using facts.memory

end Quic.AlpnLibp2p.RISCV64
