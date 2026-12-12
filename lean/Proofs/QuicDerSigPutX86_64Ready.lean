import Proofs.QuicDerSigPutX86_64Finish
import Proofs.QuicDerSigPutX86_64Parts

set_option maxHeartbeats 2000000

namespace Quic.DerSigPut.X86_64
open X86
open Quic.Baseline (Address)
open Quic.DerIntPut (address address_nat address_add contains_address region callReturn)
open Quic.DerIntPut.X86_64 (ByteFrame)
open Quic.Put24.Contract (Load)

theorem middleFrame {os : OS} {l : Load os.profile} {g : Guest} {t v : Cpu}
    (entry : Loaded os l g)
    (mid : Middle l.actualEntry (nestedEntry l) ((key (os := os) l g).stackBase os.profile) t v) :
    ByteFrame (fun a => (region ((key (os := os) l g).stackBase os.profile) 8).Contains a) t.mem v.mem := by
  rw [mid.mem]
  apply ByteFrame.word
  have full : (region ((key (os := os) l g).stackBase os.profile) 56).Valid := by
    cases os <;> exact entry.geometry.stackValid
  have valid := regionSub (offset := 0) (size := 8) full (by decide) (by decide)
  rw [Quic.DerIntPut.address_zero] at valid
  exact fun _ hi => contains_address valid hi

theorem finishReady {os : OS} {l a b : Load os.profile} {g t z : Guest} {u v : Cpu}
    (entry : Loaded os l g) (links : Linked l a b)
    (start : Prologue l.actualEntry (nestedEntry l) ((key (os := os) l g).stackBase os.profile) g.cpu u)
    (first : Called os l a g u t false)
    (mid : Middle l.actualEntry (nestedEntry l) ((key (os := os) l g).stackBase os.profile) t.cpu v)
    (second : Called os l b g v z true)
    (savedDst : t.cpu.mem.readSize .q (address ((key (os := os) l g).stackBase os.profile) 16) = (key (os := os) l g).dst)
    (savedCnt : t.cpu.mem.readSize .q (address ((key (os := os) l g).stackBase os.profile) 24) = (key (os := os) l g).written) :
    let p := key (os := os) l g
    let f := p.stackBase os.profile
    FinishInput l.actualEntry f z.cpu ∧
    z.cpu.mem.readSize .q (address f 16) = p.dst ∧ z.cpu.mem.readSize .q (address f 24) = p.written ∧
    z.cpu.mem.readSize .q (address f 48) = callReturn l ∧
    z.cpu.mem.readSize .q (address f 32) = t.cpu.mem.readSize .q (address f 32) := by
  dsimp only
  let p := key (os := os) l g
  let f := p.stackBase os.profile
  have full : (region f 56).Valid := by cases os <;> exact entry.geometry.stackValid
  have mf := middleFrame entry mid
  have atStack (j : Nat) (hj : j < 56) : (p.stack os.profile).Contains (address f j) := by
    cases os <;> exact contains_address full hj
  have mkeep (j : Nat) (lo : 8 ≤ j) (hi : j+8 ≤ 56) :
      v.mem.readSize .q (address f j) = t.cpu.mem.readSize .q (address f j) := by
    apply wordFrame mf
    intro i hi' h
    rw [address_add] at h
    change _ ∧ (address f (j+i)).toNat < f.toNat + 8 at h
    rw [address_nat full (show j+i < 56 by omega)] at h
    omega
  have dw := (calleeKeptWord entry second 16 (by decide) (by decide)).trans
    ((mkeep 16 (by decide) (by decide)).trans savedDst)
  have cw := (calleeKeptWord entry second 24 (by decide) (by decide)).trans
    ((mkeep 24 (by decide) (by decide)).trans savedCnt)
  have rw0 : u.mem.readSize .q (address f 48) = g.cpu.mem.readSize .q (address f 48) := by
    apply wordFrame start.frameMemory
    intro i hi h
    rw [address_add] at h
    change _ ∧ (address f (48+i)).toNat < f.toNat + 48 at h
    rw [address_nat full (show 48+i < 56 by omega)] at h
    omega
  have initial : address f 48 = g.cpu.regs.rsp := by
    cases os <;> change (g.cpu.regs.rsp - 48#64) + 48#64 = g.cpu.regs.rsp <;> bv_omega
  have ret := (calleeKeptWord entry second 48 (by decide) (by decide)).trans
    ((mkeep 48 (by decide) (by decide)).trans ((calleeKeptWord entry first 48 (by decide) (by decide)).trans
      (rw0.trans (show g.cpu.mem.readSize .q (address f 48) = callReturn l by rw [initial]; exact entry.returnWord))))
  have pc : z.cpu.rip = address l.actualEntry 65 := by
    have er : callReturn b = address l.actualEntry 65 := by
      rw [callReturn, links.secondCall]
      change address (address l.actualEntry (nestedSite os.profile true)) os.profile.callLength = _
      rw [address_add, callOffset]
      rfl
    exact second.run.2.1.trans er
  have mem : ByteFrame (frameOf os p) g.cpu.mem z.cpu.mem := by
    have startFr : ByteFrame (frameOf os p) g.cpu.mem u.mem :=
      fun addr h => start.frameMemory addr (fun h' => h (.inr (by cases os <;> exact h')))
    have midFr : ByteFrame (frameOf os p) t.cpu.mem v.mem :=
      fun addr h => mf addr (fun h' => h (.inr (by cases os <;>
        exact (Quic.DerIntPut.contains_mono (show 8 ≤ 48 by decide) h'))))
    exact ((startFr.trans (widenedFrame entry first)).trans midFr).trans (widenedFrame entry second)
  have code (addr : Address) (h : (region p.entry imageX86_64.length).Contains addr) :
      ¬ p.destination.Contains addr ∧ ¬ p.writtenWord.Contains addr ∧ ¬ (p.stack os.profile).Contains addr := by
    have separated := entry.geometry.privateWritable
    exact ⟨fun hd => separated p.destination List.mem_cons_self _ (List.mem_cons_of_mem _ List.mem_cons_self) _ hd h,
      fun hw => separated p.writtenWord (List.mem_cons_of_mem _ List.mem_cons_self) _
        (List.mem_cons_of_mem _ List.mem_cons_self) _ hw h,
      fun hs => separated (p.stack os.profile) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        _ (List.mem_cons_of_mem _ List.mem_cons_self) _ hs h⟩
  have img := wrapperImageFrame entry.image mem (fun i hi owns => by
    obtain ⟨hd, _, hs⟩ := code _ (contains_address entry.geometry.codeValid.1 hi)
    exact owns.elim hd (fun h => hs (stackWritableInside h)))
  refine ⟨⟨pc, second.sp.trans (congrArg (fun p : Address => p+8) mid.sp), second.live, img,
    ?_, ?_, ?_, ?_, ?_, ?_⟩, dw, cw, ret,
    (calleeKeptWord entry second 32 (by decide) (by decide)).trans (mkeep 32 (by decide) (by decide))⟩
  · rw [dw]
    exact Nat.le_trans (Nat.add_le_add_left (show 2 ≤ 72 by decide) _) entry.geometry.valuesValid.2.1
  · rw [cw]; exact entry.geometry.valuesValid.2.2
  · intro i hi j hj
    rw [dw, cw, address_add]
    have hj' : j ≤ 48 := by simp at hj; omega
    have loc := atStack (j+i) (by omega)
    exact fun h => h.elim
      (fun h => entry.geometry.outputDisjoint.2.1 _ (Quic.DerIntPut.contains_mono (show 2 ≤ 72 by decide) h) loc)
      (fun h => entry.geometry.outputDisjoint.2.2 _ h loc)
  · intro i hi
    rw [dw, cw]
    obtain ⟨hd, hw, _⟩ := code _ (contains_address entry.geometry.codeValid.1 hi)
    exact fun h => h.elim (fun h => hd (Quic.DerIntPut.contains_mono (show 2 ≤ 72 by decide) h)) hw
  · rw [show l.actualEntry-96 = nestedEntry l by cases os <;> rfl]
    have loc := contains_address entry.geometry.codeValid.2.1 (show 0 < Quic.DerIntPut.imageExtent os.profile by cases os <;> decide)
    rw [Quic.DerIntPut.address_zero] at loc
    exact (entry.executable _ (.inr (by cases os <;> exact loc))).2
  · rw [ret]; exact entry.returnCanonical

end Quic.DerSigPut.X86_64
