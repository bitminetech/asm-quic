import Expected.QuicTlsHashRISCV64Execution
import Proofs.QuicTlsHashRISCV64Retire

noncomputable section
namespace Quic.TlsHash.RISCV64.Native
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM
open Crypto.RISCV64 Crypto.RISCV64.SailPort

set_option maxHeartbeats 800000
set_option maxRecDepth 12000

variable {q : Scope} {p : Placement} {m : Machine} {s : CPU}


open Crypto.ARM64.Imported (address_reconstruct)
attribute [local irreducible] Crypto.RISCV64.image

theorem fetchAt (P : Platform q) (v : Match q m s)
    (even : s.pc.toNat % 2 = 0)
    (bound : (s.pc - q.code).toNat + 4 ≤ Crypto.RISCV64.image.size) :
    (Quic.RVPlatform.fetch ()).run m = .ok (instructionBits s.mem s.pc) m := by
  have atPC := address_reconstruct q.code s.pc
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
    have grant := P.fetch m v.live _ 4 (Or.inr rfl) bound (by rw [atPC];exact fit)
    rw [atPC] at grant
    simpa only [v.mirror.read, readValue_four] using fetch_bytes_from_RAM s.pc grant
  · intro _
    have grant := P.fetch m v.live (s.pc-q.code).toNat 2 (Or.inl rfl) (by omega) (by rw [atPC]; exact even)
    rw [atPC] at grant
    simpa only [v.mirror.read,readValue_two] using fetch_bytes_from_RAM s.pc grant
  · intro _ _
    have high : q.code + BitVec.ofNat 64 ((s.pc-q.code).toNat + 2) = s.pc + 2#64 := by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, atPC]
    have grant := P.fetch m v.live _ 2 (Or.inl rfl) bound (by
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


theorem step (P : Platform q) (v : Match q m s) {i : Instruction}
    (loaded : ImageLoaded q.code s.mem)
    (decoded : decodeAt (s.pc-q.code).toNat = some i)
    (boundary : (s.pc-q.code).toNat ∈ shaStarts)
    (data : ∀ a ∈ i.observations s, GrantAt q a)
    (allowed : (i.observations s).all (Access.permitted s.mem) = true) :
    ∃ out, RetiredStep m out i s ∧ Match q out (i.step s) ∧ Frame q m out := by
  have profile := P.profile m v.live
  have source := sha_certificate m ⟨profile.misa,profile.noLandingPads⟩ _ boundary
  have control := sha_site boundary decoded
  have even : s.pc.toNat % 2 = 0 :=
    beq_iff_eq.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp allowed _ List.mem_cons_self)).1
  obtain ⟨size, ast, legacy, parsed, projected, localDecoded⟩ := source
  rw [decoded] at localDecoded
  obtain rfl := Option.some.inj localDecoded
  obtain ⟨form,rfl⟩ := imageDecoded projected
  have exec := projected_retires (bytes := i.bytes) P v even control.1 form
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

theorem path {out : CPU} {code : List Instruction}
    (P : Platform q) (path : ImageExecution q.code s code out) (perms : PermittedPath q.code s code)
    (hasReturn : ∃ i ∈ code, i.op = .ret)
    (grants : ∀ a ∈ accessTrace code s, GrantAt q a)
    (boundary : (s.pc-q.code).toNat ∈ shaStarts) (view : Match q m s) :
    ∃ final, FirstReturn m code.length (accessTrace code s) final ∧
      Match q final out ∧ Frame q m final := by
  induction path generalizing m with
  | nil => simp at hasReturn
  | @cons s out i tail decoded last rest ih =>
    cases perms with
    | cons loaded allowed tailPerms =>
      have site := sha_site boundary decoded
      obtain ⟨after,one,agree,frame⟩ := step P view loaded decoded boundary
        (fun a ha => grants a (List.mem_append_left _ ha)) allowed
      rw [List.length_cons,accessTrace]
      by_cases returns : i.op = .ret
      · have endOfCall := last returns
        subst tail
        cases rest
        rw [accessTrace,List.append_nil]
        exact ⟨after,.last one returns,agree,frame⟩
      · have nextStart := site.2 _ (step_offset returns)
        obtain ⟨a,ha,ra⟩ := hasReturn
        have tailRet : ∃ a ∈ tail, a.op = .ret :=
          ⟨a,(List.mem_cons.mp ha).resolve_left (fun h => returns (h ▸ ra)),ra⟩
        obtain ⟨final,ran,lastView,lastSys⟩ := ih tailPerms tailRet
          (fun a ha => grants a (List.mem_append_right _ ha)) nextStart agree
        exact ⟨final,.more one returns ran,lastView,frame.trans lastSys⟩

#print axioms path
end Quic.TlsHash.RISCV64.Native
