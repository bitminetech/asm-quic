import Proofs.QuicRecvPNX86CalleeRebind

namespace Quic.RecvPN.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Load)
open Linked (addr retPC)

set_option maxRecDepth 12000

def WorkingMem (g : Guest) (m : Mem) : Prop :=
  ∀ a, ¬ (⟨frame g.machine, 96⟩ : Region).Contains a → ¬ g.layout.spaceRegion.Contains a →
    m.read a = g.machine.mem.read a

theorem FrameOnly.working {g : Guest} {m : Mem} (frameOnly : FrameOnly g.machine m) : WorkingMem g m :=
  fun a h _ => frameOnly a h

theorem spaceSubregion {g : Guest} {os : OS} {l : Load os.profile}
    (loaded : Loaded os l g) : ∀ a, g.layout.spaceRegion.Contains a → g.layout.space.Contains a := by
  intro a inside
  exact ⟨inside.1, Nat.lt_of_lt_of_le inside.2 (Nat.add_le_add_left loaded.geom.extent.1 _)⟩

theorem spaceImageApart {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    (r : Region) (member : r ∈ codeRegions l) : g.layout.spaceRegion.Disjoint r := by
  intro a space code
  exact (List.pairwise_cons.mp loaded.geom.separate).1 r (by simp [member]) _
    (spaceSubregion loaded a space) code

theorem spaceRegionValid {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g) :
    g.layout.spaceRegion.Valid := Nat.le_trans (Nat.add_le_add_left loaded.geom.extent.1 _)
      (loaded.geom.valid g.layout.space (by simp))

theorem keepWorking {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {m : Mem} (working : WorkingMem g m) {p v : Word}
    (target : Fits ⟨frame g.machine, 96⟩ p 8 ∨ Fits g.layout.spaceRegion p 8) :
    WorkingMem g (m.writeSize .q p v) := by
  intro a offFrame offSpace
  change (m.writeN p v 8).read a = _
  rw [writeNOutside, working a offFrame offSpace]
  intro i hi same
  rcases target with framed | space
  · have b := regionAt (r := ⟨p,8⟩) (Nat.le_trans framed.2 (frameValid loaded)) hi
    exact offFrame (same.symm ▸ ⟨Nat.le_trans framed.1 b.1, Nat.lt_of_lt_of_le b.2 framed.2⟩)
  · have b := regionAt (r := ⟨p,8⟩) (Nat.le_trans space.2 (spaceRegionValid loaded)) hi
    exact offSpace (same.symm ▸ ⟨Nat.le_trans space.1 b.1, Nat.lt_of_lt_of_le b.2 space.2⟩)

theorem workingImage {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {m : Mem} (working : WorkingMem g m) {code : Linked.Code} {base : Word}
    (member : (⟨base,code.bytes.length⟩ : Region) ∈ codeRegions l)
    (img : HasImage g.machine.mem base code.bytes) : HasImage m base code.bytes := by
  intro i hi
  have onCode := regionAt (r := ⟨base,code.bytes.length⟩) (loaded.geom.valid _ (by simp [member])) hi
  rw [working _ (fun onFrame => frameDisjoint loaded _ member _ onCode onFrame)
    (fun onSpace => spaceImageApart loaded _ member _ onSpace onCode)]
  exact img i hi

theorem workingRecv {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {m : Mem} (working : WorkingMem g m) : HasImage m l.actualEntry Linked.recvX86.bytes :=
  workingImage loaded working (by simp [x86CodeRegions, receiverRegion])
    (by simpa only [profile_is_x86] using loaded.recvText)

theorem spaceWordFits {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {off : Nat} (bound : off + 8 ≤ spaceSize) :
    Fits g.layout.spaceRegion (addr g.layout.space.base off) 8 := by
  have valid := spaceRegionValid loaded
  change g.layout.space.base.toNat + spaceSize ≤ 2^64 at valid
  change g.layout.space.base.toNat ≤ (addr g.layout.space.base off).toNat ∧
    (addr g.layout.space.base off).toNat + 8 ≤ g.layout.space.base.toNat + spaceSize
  rw [addrValue _ _ (by omega)]
  omega

theorem spaceWordIn {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {a : Address} (fits : Fits g.layout.spaceRegion a 8) {j : Nat} (inside : j < 8) :
    g.layout.spaceRegion.Contains (addr a j) := by
  have b := regionAt (r := ⟨a,8⟩) (Nat.le_trans fits.2 (spaceRegionValid loaded)) inside
  exact ⟨Nat.le_trans fits.1 b.1, Nat.lt_of_lt_of_le b.2 fits.2⟩

theorem spaceStack {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g) :
    g.layout.spaceRegion.Disjoint (⟨frame g.machine, 96⟩ : Region) := by
  intro a space stack
  exact (List.pairwise_cons.mp loaded.geom.separate).1 (stackRegion os.profile g.machine.regs.rsp)
    (by simp) a (spaceSubregion loaded a space) (by
      change (stackRegion os.profile g.machine.regs.rsp).Contains a
      unfold stackRegion
      rw [frameBytes]
      exact ⟨stack.1, Nat.lt_of_lt_of_le stack.2 (Nat.add_le_add_left (Nat.le_add_right _ _) _)⟩)

theorem spaceFitsSaved {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {m : Mem} (saved : SavedWords g m) {a v : Address} (fit : Fits g.layout.spaceRegion a 8) :
    SavedWords g (m.writeSize .q a v) := by
  have apart (off : Nat) (bound : off + 8 ≤ 96) :
      ∀ i < 8, ∀ j < 8, addr (addr (frame g.machine) off) i ≠ addr a j := by
    intro i hi j hj eq
    rw [address_add] at eq
    exact spaceStack loaded _ (spaceWordIn loaded fit hj)
      (eq ▸ regionAt (frameValid loaded) (by change off + i < 96; omega))
  refine ⟨?_, ?_⟩
  · rw [wordOutside _ _ _ _ (apart 40 (by decide))]
    exact saved.1
  · intro j hj
    rw [spillLocation _ (by omega), wordOutside _ _ _ _ (apart _ (by omega)), ← spillLocation _ (by omega)]
    exact saved.2 j hj

end Quic.RecvPN.X86_64
