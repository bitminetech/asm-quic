import Expected.QuicHpCoreRISCV64Observation
import Proofs.QuicHpCoreRISCV64Retire
import Proofs.QuicHkdfExtractRISCV64Local
import Proofs.AsmCrypto.AES128CTR.RISCV64SailImages

noncomputable section
namespace Quic.HpCore.RISCV64.Linux
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM
open Quic.TlsHash.RISCV64.Native
open Crypto.RISCV64 (Addr CPU Access)
open Crypto.RISCV64.SailPort
open Quic.TlsHash.RISCV64 (view)
open Crypto.AES128CTR.RISCV64
open Crypto.ARM64.Imported (address_reconstruct)
open Crypto.Keccak256 (byteLength DecodedBytes decodeSequence instructionAt)
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000
variable {q : Scope} {m : Machine} {s : CPU}


private theorem fetch_mem (op : Op) (s : CPU) : Access.fetch s.pc op.width ∈ op.accesses s := by
  cases op with
  | core inner => exact Crypto.Poly1305.RISCV64.sail_head_fetch inner s
  | loadUnsignedWord | setIfZero | xorImmediate | branchNonnegative => simp [Op.accesses, Op.width]

private theorem decoded_site {r : CtrRoutine} {off : Nat} {op : Op}
    (parsed : r.decode off = some op) :
    Nonempty (DecodedBytes decodeChunk Op.width r.bytes 0 off op) := by
  unfold CtrRoutine.decode instructionAt at parsed
  obtain ⟨sites, scanned, lookup⟩ := Option.bind_eq_some_iff.mp parsed
  obtain ⟨entry, picked, exactOp⟩ := Option.bind_eq_some_iff.mp lookup
  have site : entry = (off, op) :=
    Prod.ext (by simpa using List.find?_some picked) (Option.some.inj exactOp)
  have present := List.mem_of_find?_eq_some picked
  rw [site] at present
  exact Crypto.Keccak256.decodedBytes scanned present


private theorem decodedWidth {bits : FetchResult} {m : Machine} {n : Nat} {r : DecodeResult}
    (result : decodeFetched m bits = some (n,r)) : width bits = n := by
  cases bits <;> simp only [decodeFetched, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at result
  all_goals exact result.1

variable {base : Addr} {t : CPU} {xs : List (List Access)}

theorem retire (P : Platform q) (F : CodeFetch q base) (v : Match q m s)
    {r : CtrRoutine} {op : Op}
    (code : CtrCodeLoaded base s.mem) (fetched : r.fetch base s = some op)
    (mem : Accesses q s (op.accesses s)) :
    ∃ out, Observation m out (op.accesses s) ∧ Match q out (op.step s) ∧ Frame q m out := by
  let off := (s.pc - r.address base).toNat
  have position : s.pc = r.address base + BitVec.ofNat 64 off := (address_reconstruct _ _).symm
  obtain ⟨expected,parsed,_⟩ := Option.bind_eq_some_iff.mp fetched
  have same := Option.some.inj ((r.fetch_loaded code position (s.pc-r.address base).isLt parsed).symm.trans fetched)
  subst expected
  obtain ⟨site⟩ := decoded_site parsed
  have member := (congrArg (site.bytes ∈ ·) site.partition).mpr (List.mem_append_right _ List.mem_cons_self)
  have valid := ctr_site_valid member site.decoded
  have even : s.pc.toNat % 2 = 0 := beq_iff_eq.mp
    (Bool.and_eq_true_iff.mp (List.all_eq_true.mp mem.permitted _ (fetch_mem op s))).1
  have packed := ctr_chunks_packed r _ member
  have profile := P.profile m v.live
  have cert := ctr_certificates m r _ ⟨profile.misa,profile.noLandingPads⟩ (DecodedBytes.live_chunk site (code.bytes r)).1
  obtain ⟨ast,dec,proj⟩ := certified_packed_chunk_fetched site (code.bytes r) position packed cert
  have bound := CtrRoutine.decode_extent parsed
  have minimum : 2 ≤ op.width := by rw [← site.size,packed];split <;> decide
  have actual := Quic.HkdfExtract.RISCV64.fetchLocal P v (F m v.live r) even (by omega)
  obtain ⟨out,retired,agree,frame⟩ := aesOperands_retire P v even valid mem proj
  exact ⟨out,.issue (i:=op) v.regs ⟨_,actual,decodedWidth dec⟩
    ⟨ast,stepScalar_of_fetch actual dec (run_currentlyEnabled_zca m profile.misa) retired,proj⟩,agree,frame⟩

structure Loaded (q : Scope) (base : Addr) (s : CPU) : Prop where
  code : CtrCodeLoaded base s.mem
  reads : ∀ p, (s.mem.perm p).r = true → q.read p
  writes : ∀ p, ((s.mem.perm p).w && !(s.mem.perm p).x) = true → q.write p

theorem Loaded.grants (h : Loaded q base s) (a : Access) (ok : a.permitted s.mem = true) :
    GrantAt q a := by
  cases a with
  | fetch => trivial
  | read p w =>
    intro j hj
    simp only [Access.permitted, Arm64.Memory.canRead, Bool.and_eq_true] at ok
    exact h.reads _ ((Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp ok.2.1 j hj)
  | write p w =>
    intro j hj
    simp only [Access.permitted, Arm64.Memory.canWrite, Bool.and_eq_true] at ok
    exact h.writes _ ((Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp ok.2 j hj)

theorem path (P : Platform q) (F : CodeFetch q base)
    (v : Match q m s) (h : Loaded q base s) (run : CtrNativeRun base s xs t) :
    ∃ out, Run m xs out ∧ Match q out t ∧ Frame q m out ∧
      ∀ e ∈ xs, ∀ a ∈ e, GrantAt q a := by
  induction run generalizing m with
  | nil =>
    exact ⟨m,.nil _,v,⟨⟨⟨fun _ _ => rfl,rfl,rfl,rfl,rfl⟩,fun _ i => i⟩,fun _ _ => rfl⟩,by simp⟩
  | @step s t r op events fetched allowed _ ih =>
    have data : Accesses q s (op.accesses s) :=
      ⟨allowed,fun a ha => h.grants a (List.all_eq_true.mp allowed a ha)⟩
    obtain ⟨next,head,view,same⟩ := retire P F v h.code fetched data
    have held : Loaded q base (op.step s) := by
      refine ⟨h.code.after_step allowed,?_,?_⟩
      · intro p;rw [op.permissions];exact h.reads p
      · intro p;rw [op.permissions];exact h.writes p
    obtain ⟨out,run,result,frame,rights⟩ := ih view held
    refine ⟨out,.cons head run,result,same.trans frame,?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | tail
    · exact data.grants
    · exact rights e tail

#print axioms path

end Quic.HpCore.RISCV64.Linux
