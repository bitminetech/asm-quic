import Expected.QuicHkdfExtractRISCV64Trace
import Proofs.QuicHkdfExtractRISCV64Retire
import Proofs.QuicTlsHashRISCV64Execution
import Proofs.AsmCrypto.HKDFSHA256.RISCV64SailAcceptedOffsets

noncomputable section
namespace Quic.HkdfExtract.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.TlsHash.RISCV64.Native
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.HMACSHA256 (Routine)
local notation "Hop" => Crypto.HMACSHA256.RISCV64.Op

set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

variable {q : Scope} {m : Machine} {s : CPU}

open Quic.TlsHash.RISCV64 (view)
open Crypto.ARM64.Imported (address_reconstruct)
open Crypto.HMACSHA256.RISCV64 (routineAddress localBodies LocalDecodeCertificate HMACBody)
open Sail.ConcurrencyInterfaceV1.PreSail

theorem fetchLocal {base : Addr} {size : Nat} (P : Platform q) (v : Match q m s)
    (grant : ∀ i n : Nat, (n = 2 ∨ n = 4) → i+n ≤ size →
      (base + BitVec.ofNat 64 i).toNat % n = 0 →
      OrdinaryRead (view q.mapping m) m (base + BitVec.ofNat 64 i) n (.InstructionFetch ()))
    (even : s.pc.toNat % 2 = 0)
    (bound : (s.pc - base).toNat + 4 ≤ size) :
    (Quic.RVPlatform.fetch ()).run m = .ok (instructionBits s.mem s.pc) m := by
  have atPC := address_reconstruct base s.pc
  apply fetch_of_granules _ _ _ v.regs.pc (halfwordAddress _ even)
    (run_currentlyEnabled_zca m (P.profile m v.live).misa)
  · intro aligned
    have fit : s.pc.toNat % 4 = 0 := by
      apply Classical.byContradiction
      intro ne
      have no : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := by
        simp [is_aligned_vaddr, Sail.BitVec.toNatInt]
        change (s.pc.toNat : Int).tmod (↑(4 : Nat)) ≠ (↑(0 : Nat) : Int)
        rw [← Int.ofNat_tmod]
        exact fun x => ne (Int.ofNat_inj.mp x)
      simp [aligned] at no
    have grant := grant _ 4 (Or.inr rfl) bound (by rw [atPC];exact fit)
    rw [atPC] at grant
    simpa only [v.mirror.read, readValue_four] using fetch_bytes_from_RAM s.pc grant
  · intro _
    have grant := grant (s.pc-base).toNat 2 (Or.inl rfl) (by omega) (by rw [atPC]; exact even)
    rw [atPC] at grant
    simpa only [v.mirror.read,readValue_two] using fetch_bytes_from_RAM s.pc grant
  · intro _ _
    have high : base + BitVec.ofNat 64 ((s.pc-base).toNat + 2) = s.pc + 2#64 := by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, atPC]
    have grant := grant _ 2 (Or.inl rfl) bound (by
      rw [high,BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64),
        Nat.add_mod,even];rfl)
    rw [high] at grant
    simpa only [v.mirror.read,readValue_two] using fetch_bytes_from_RAM s.pc grant

private theorem imageDecoded {width : Nat} {ast : instruction} {i : Instruction}
    (p : shaInstruction (width,ast) = some i) : scalarOp ast = some i.op ∧ width = i.bytes := by
  cases h : scalarOp ast with
  | none => simp [shaInstruction, h] at p
  | some op =>
    have eq : (⟨op,width⟩ : Instruction) = i := Option.some.inj (by simpa [shaInstruction, h] using p)
    subst i
    exact ⟨rfl,rfl⟩

private theorem decodedWidth {bits : FetchResult} {m : Machine} {n : Nat} {r : DecodeResult}
    (result : decodeFetched m bits = some (n,r)) : width bits = n := by
  cases bits <;> simp only [decodeFetched, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at result
  all_goals exact result.1



def LocalFetch (q : Scope) (base : Addr) : Prop :=
  ∀ m, q.live m → ∀ r ∈ localBodies, ∀ i n : Nat, (n = 2 ∨ n = 4) → i+n ≤ r.image.size + 2 →
    (routineAddress base r + BitVec.ofNat 64 i).toNat % n = 0 →
    OrdinaryRead (view q.mapping m) m (routineAddress base r + BitVec.ofNat 64 i) n (.InstructionFetch ())

theorem localStep {base : Addr} {r : Routine} {op : Hop}
    (P : Platform q) (F : LocalFetch q base) (v : Match q m s)
    (body : r ∈ localBodies)
    (linked : r.fetch (Crypto.HMACSHA256.RISCV64.decodeAt r) Crypto.HMACSHA256.RISCV64.Op.width
      (routineAddress base r) s.pc s.mem.read8 = some op)
    (data : ∀ a ∈ operands op s, GrantAt q a)
    (allowed : (operands op s).all (Access.permitted s.mem) = true) :
    ∃ out, Observation m out (operands op s) ∧ Match q out (op.step s) ∧ Frame q m out := by
  have prof := P.profile m v.live
  have cfg : DecodeProfile m := ⟨prof.misa,prof.noLandingPads⟩
  have cert : LocalDecodeCertificate base m r s op := by
    by_cases h : HMACBody r
    · exact .hmac_body h cfg linked
    · exact Crypto.HKDFSHA256.RISCV64.certified_hkdf_decode cfg body h linked
  obtain ⟨n,ast,w,minimum,decoded,projected,shared⟩ := cert.decode m cfg
  have even : s.pc.toNat % 2 = 0 :=
    beq_iff_eq.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp allowed _ List.mem_cons_self)).1
  have effect := hmac_retiresTo_of_projected_width m s P v n ast op _ projected w prof.misa
    (by decide) (fun d disp h => evenAddress_add even (cert.jumpImmediate d disp h))
  have ran : Effect q m n ast (op.step s) := by
    apply effect
    intro i eq
    obtain ⟨same,valid⟩ := shared i eq
    obtain ⟨form,len⟩ := imageDecoded eq
    subst op
    subst n
    exact projected_retires P v even valid form
      (fun a ha => data a (List.mem_cons_of_mem _ ha))
      (fun a ha => List.all_eq_true.mp allowed a (List.mem_cons_of_mem _ ha))
  obtain ⟨out,retired,agree,frame⟩ := ran
  have bound := (Crypto.HMACSHA256.RISCV64.linked_fetch_bytes r base s op linked).2.1
  have actual := fetchLocal P v (F m v.live r body) even (by omega)
  have dec := Crypto.HMACSHA256.RISCV64.hmac_decode_from_linked_memory r base m s op ast n linked w minimum decoded
  refine ⟨out,.localOp v.regs ⟨_,actual,(decodedWidth dec).trans w.symm⟩
    ⟨ast,stepScalar_of_fetch actual dec (run_currentlyEnabled_zca m prof.misa) retired,?_⟩,agree,frame⟩
  rw [w]
  exact projected

end Quic.HkdfExtract.RISCV64
