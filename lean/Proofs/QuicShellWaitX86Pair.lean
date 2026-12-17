import Proofs.QuicShellWaitX86Timeout



namespace Quic.ShellTime.X86_64.WaitProof
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86

open Quic.ShellWait (Resources)
variable {w : Resources}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false


theorem writeTimeout (g : Geometry .wait .linuxX86 p) (us : Nat) (a b : Word)
    (sec : a = BitVec.ofNat 64 (us / 1000000))
    (ns : b = BitVec.ofNat 64 (us % 1000000 * 1000))
    (out : z = (m.writeSize .q (Wait.timeout .linuxX86 p) a).writeSize .q (Wait.timeout .linuxX86 p+8) b) :
    MemoryFrame (transient .linux p) m z ∧ Timeout p us z := by
  let addr := Wait.timeout .linuxX86 p
  have hi : addr+8 = plus (p.frame .wait .linuxX86) 40 := by
    change p.frame .wait .linuxX86+32+8 = _
    simp [plus,BitVec.add_assoc]
  subst z a b
  constructor
  · refine MemoryFrame.trans (MemoryFrame.word _ _ _ ?_) (MemoryFrame.word _ _ _ ?_)
    · exact fun j hj => tempAt (os := .linux) g (i := 32) (n := 8) (by decide) (by decide) hj
    · change ∀ j < 8, transient .linux p (addr+8+BitVec.ofNat 64 j)
      rw [hi]
      exact fun j hj => tempAt (os := .linux) g (i := 40) (n := 8) (by decide) (by decide) hj
  · let first := m.writeSize .q addr (BitVec.ofNat 64 (us / 1000000))
    have f := MemoryFrame.word (allowed := fun x => ∃ i < 8, x = addr+8+BitVec.ofNat 64 i)
      first (addr+8) (BitVec.ofNat 64 (us % 1000000 * 1000)) (fun i hi => ⟨i,hi,rfl⟩)
    refine ⟨(MemoryFrame.read64 f addr ?_).trans (Quic.DerIntGet.X86_64.readWordWrite _ _ _),Quic.DerIntGet.X86_64.readWordWrite _ _ _⟩
    intro j hj hit
    obtain ⟨i,bi,same⟩ := hit
    rw [BitVec.add_assoc] at same
    have eq := congrArg (fun v : Word => (v-addr).toNat) same
    simp only [BitVec.add_comm addr,BitVec.add_sub_cancel,BitVec.toNat_add,
      BitVec.toNat_ofNat] at eq
    change j % 2^64 = (8+i%2^64)%2^64 at eq
    omega

theorem scaledMillis (x : Val) : (Value.imulPair .q x 1000).1 = x * 1000 := by
  have low (v : Int) : BitVec.ofNat 64 ((v % 2^128).toNat % 2^64) = BitVec.ofInt 64 v := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat,Nat.mod_mod]
    change (v % 2^128).toNat % (2^64 : Int).toNat = (v % 2^64).toNat
    rw [← Int.toNat_emod (Int.emod_nonneg _ (by decide)) (by decide),
      Int.emod_emod_of_dvd _ (show (2^64:Int) ∣ 2^128 from ⟨2^64,by decide⟩)]
  have signed : Value.sval .q x = x.toInt := by
    rw [Value.sval,fullVal,BitVec.toInt_eq_toNat_cond]
    change (if x.msb then (x.toNat:Int) - 18446744073709551616 else x.toNat) = _
    simp only [BitVec.msb_eq_decide,decide_eq_true_eq];split <;> split <;> omega
  change BitVec.ofNat 64 (((Value.sval .q x * 1000) % 2^128).toNat % 2^64) = _
  rw [low,signed,BitVec.ofInt_mul,BitVec.ofInt_toInt];rfl


end Quic.ShellTime.X86_64.WaitProof
