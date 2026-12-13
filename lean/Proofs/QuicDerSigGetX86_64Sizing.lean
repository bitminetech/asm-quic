import Proofs.QuicDerSigGetX86_64Capacity

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

namespace Quic.DerSigGet.X86_64
open X86
open Quic.Baseline (Address)
open Quic.DerIntGet (Access address callReturn region)
open Quic.Put24.Contract (Load)

def sizingTrace (p : Public) : List Access :=
  capacityTrace p ++ [⟨address p.entry 186, none, none⟩,
    ⟨address p.entry 191, none, none⟩, ⟨address p.entry 205, none, none⟩,
    ⟨address p.entry 209, some (p.sp, 8), none⟩]

theorem sizingFailure {os : OS} {l : Load os.profile} {g : Invocation} (h : Loaded os l g)
    (short : let p := key (os := os) l g.cpu
      p.foundCapacity < 8 ∨ p.signatureCapacity < 64) :
    let p := key (os := os) l g.cpu
    ∃ t, (registered os).run l g (sizingTrace p) t ∧
      (registered os).mappedCalls l g (sizingTrace p) t ∧
      (registered os).abi l g t ∧ t.cpu.regs.rax = 1 ∧ t.cpu.mem = g.cpu.mem := by
  let p := key (os := os) l g.cpu
  let b := l.actualEntry
  obtain ⟨u, headRun, route, mem, sp, live, frame, _⟩ := capacityPrefix h
  have pc : u.rip = address b (offset ⟨41, by decide⟩) := by
    change u.rip = address b 186
    simpa only [capacitySite, if_pos short] using route
  let v := scalar b u 41
  let w := scalar b v 42
  let x := scalar b w 47
  let t := scalar b x 48
  have stack : x.regs.rsp = g.cpu.regs.rsp := by
    change u.regs.rsp + 72#64 = _
    rw [sp]
    bv_omega
  have same : x.mem = g.cpu.mem := mem
  have retWord : x.mem.readSize .q x.regs.rsp = callReturn l := by
    rw [same, stack]
    exact h.returnWord
  have img : HasImage b u.mem := mem.symm ▸ h.image
  have ready : BlockReady b [41,42,47,48] u :=
    ⟨by decide, pc, img, by intro bad; contradiction,
      by decide, rfl, img, by intro bad; contradiction,
      by decide, rfl, img, by intro bad; contradiction,
      by decide, rfl, img, by intro _; rw [retWord]; exact h.returnCanonical, trivial⟩
  have valid := codeCanonical h
  obtain ⟨tail, tailFrame, idle⟩ := blockExec (integer := integerActual l) ready live valid.1 valid.2
  have events : blockTrace b [41,42,47,48] u = [⟨address p.entry 186, none, none⟩,
      ⟨address p.entry 191, none, none⟩, ⟨address p.entry 205, none, none⟩,
      ⟨address p.entry 209, some (p.sp, 8), none⟩] := by
    change [Access.mk u.rip none none, ⟨address b 191, none, none⟩,
      ⟨address b 205, none, none⟩, ⟨address b 209, some (x.regs.rsp, 8), none⟩] = _
    rw [pc, stack]
    rfl
  rw [events] at tail
  have run : Executes b (integerActual l) (sizingTrace p) g.cpu t := append headRun tail
  have scope : ∀ e ∈ sizingTrace p, (region p.entry imageX86_64.length).Contains e.pc := by
    have imageRange := h.geometry.valid (region p.entry imageX86_64.length) (by simp [p])
    have site (i : Nat) (hi : i < imageX86_64.length) :
        (region p.entry imageX86_64.length).Contains (address p.entry i) :=
      Quic.DerIntGet.contains_of_index _ imageRange hi
    intro e member
    rw [sizingTrace, List.mem_append] at member
    rcases member with member | member
    · simp only [capacityTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with (rfl | rfl | rfl) | tail
      · simpa only [Quic.DerIntGet.address_zero] using site 0 (by decide)
      · exact site 4 (by decide)
      · exact site 9 (by decide)
      · split at tail
        · contradiction
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at tail
          rcases tail with rfl | rfl
          · exact site 15 (by decide)
          · exact site 20 (by decide)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl
      all_goals exact site _ (by decide)
  have outside : ∀ e ∈ sizingTrace p, e.pc ≠ callReturn l := by
    intro e he eq
    apply h.geometry.returnOutside.1
    change (region p.entry imageX86_64.length).Contains (callReturn l)
    rw [← eq]
    exact scope e he
  have returned : t.rip = callReturn l := retWord
  have restored : t.regs.rsp = g.cpu.regs.rsp + 8 := by
    change x.regs.rsp + 8 = _
    rw [stack]
  exact ⟨{g with cpu := t}, ⟨run, returned, outside, rfl⟩, Or.inl ⟨run, scope⟩,
    ⟨returned, idle, restored, frame.trans tailFrame⟩, rfl, same⟩

end Quic.DerSigGet.X86_64
