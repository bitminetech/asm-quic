import Proofs.QuicTlsHashRISCV64Execution
import Proofs.AsmCrypto.RISCV64.SailAcceptedOffsets

noncomputable section
namespace Quic.HkdfExtract.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.TlsHash.RISCV64.Native
open Crypto.RISCV64 Crypto.RISCV64.SailPort

set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

variable {q : Scope} {m : Machine} {s : CPU}


open Crypto.ARM64.Imported (address_reconstruct)
attribute [local irreducible] Crypto.RISCV64.image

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


theorem shaStep (P : Platform q) (v : Match q m s) {i : Instruction}
    (loaded : ImageLoaded q.code s.mem)
    (decoded : decodeAt (s.pc-q.code).toNat = some i)
    (data : ∀ a ∈ i.observations s, GrantAt q a)
    (allowed : (i.observations s).all (Access.permitted s.mem) = true) :
    ∃ out, RetiredStep m out i s ∧ Match q out (i.step s) ∧ Frame q m out := by
  have profile := P.profile m v.live
  obtain ⟨source,control⟩ := sha_certificate_at_accepted m
    ⟨profile.misa,profile.noLandingPads⟩ decoded
  have even : s.pc.toNat % 2 = 0 :=
    beq_iff_eq.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp allowed _ List.mem_cons_self)).1
  obtain ⟨size, ast, legacy, parsed, projected, localDecoded⟩ := source
  rw [decoded] at localDecoded
  obtain rfl := Option.some.inj localDecoded
  obtain ⟨form,rfl⟩ := imageDecoded projected
  have exec := projected_retires (bytes := i.bytes) P v even control form
    (fun a ha => data a (List.mem_cons_of_mem _ ha))
    (fun a ha => List.all_eq_true.mp allowed a (List.mem_cons_of_mem _ ha))
  obtain ⟨out,retired,agree,same⟩ := exec
  let off := (s.pc-q.code).toNat
  have bound : off + 4 ≤ Crypto.RISCV64.image.size := by
    have limit := (decodeAt_range decoded).2
    have space : codeEnd + 4 ≤ Crypto.RISCV64.image.size := by decide +kernel
    change off + i.bytes ≤ codeEnd at limit
    omega
  have atPC := address_reconstruct q.code s.pc
  have low := loaded_half q.code s.mem loaded off (by omega)
  have word := loaded_word q.code s.mem loaded off bound
  change q.code + BitVec.ofNat 64 off = s.pc at atPC
  rw [atPC] at low word
  have fetched := fetchAt P v even bound
  have dec := decodeFetched_of_image (off := off) (read := fun n => Crypto.RISCV64.image[n]!.toBitVec) low word parsed
  have compressed := run_currentlyEnabled_zca m profile.misa
  exact ⟨out,⟨v.regs,⟨_,fetched,decodedWidth dec⟩,⟨ast,stepScalar_of_fetch fetched dec compressed retired,form⟩⟩,
    agree,same⟩

end Quic.HkdfExtract.RISCV64
