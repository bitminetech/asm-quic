import Proofs.RISCV64Resident
import Expected.QuicTlsHashRISCV64Trace
import Proofs.QuicTlsHashRISCV64Decode

namespace Quic.TlsHash.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
variable {profile : LinkProfile}

theorem Kept.refl (s : RAMMachine) : Kept s s :=
  ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, .refl _⟩

theorem Kept.trans {s t u : RAMMachine} (a : Kept s t) (b : Kept t u) : Kept s u :=
  ⟨fun r h => (b.registers r h).trans (a.registers r h), b.tags.trans a.tags,
    b.effects.trans a.effects, b.cycles.trans a.cycles, b.nondeterminism.trans a.nondeterminism,
    a.retains.trans b.retains⟩

theorem frame_refl (s : RAMMachine) (writes : Nat → Prop) : Frame s s writes :=
  ⟨Kept.refl s, fun _ _ => rfl⟩

theorem frame_trans {s t u : RAMMachine} {writes : Nat → Prop}
    (a : Frame s t writes) (b : Frame t u writes) : Frame s u writes :=
  ⟨a.1.trans b.1, fun i h => (b.2 i h).trans (a.2 i h)⟩

theorem frame_put {s t : RAMMachine} {writes : Nat → Prop} (h : Frame s t writes)
    (r : Register) (v : RegisterType r) (can : volatile r = true) : Frame s (put t r v) writes := by
  refine ⟨h.1.trans ⟨?_, rfl, rfl, rfl, rfl, fun _ h => h⟩, h.2⟩
  intro q hq
  apply read_put_other
  intro eq
  subst q
  simp only [can, Bool.true_eq_false] at hq

theorem frame_weaken {s t : RAMMachine} {a b : Nat → Prop} (h : Frame s t a)
    (inside : ∀ i, a i → b i) : Frame s t b :=
  ⟨h.1, fun i apart => h.2 i (fun h => apart (inside i h))⟩

theorem prefix_allowed {p : Placement} {s t : RAMMachine} (h : Frame s t (callerWrites p s)) :
    Frame s t (allowedWrites p s) := frame_weaken h (fun _ h => Or.inl h)

theorem code_loaded {p : Placement} {s t : RAMMachine} {base : Address}
    (e : EntryConditions p profile base s) (frame : Frame s t (allowedWrites p s)) :
    ∀ i < (image profile).length, (view p t).byteAt (base + BitVec.ofNat 64 i) = (image profile)[i]!.toBitVec := by
  intro i hi
  have same := frame.2 _ (e.codeSeparate i hi)
  exact (congrArg (fun o : Option (BitVec 8) => o.getD 0) same).trans (e.codeLoaded i hi)

theorem offset_nat (a : Address) (i : Nat) (fit : a.toNat + i < 2^64) :
    (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by omega), Nat.mod_eq_of_lt fit]

def halfAt (profile : LinkProfile) (i : Nat) : BitVec 16 := (image profile)[i+1]!.toBitVec ++ (image profile)[i]!.toBitVec

private theorem half_loaded {p : Placement} {s t : RAMMachine} {base : Address}
    (e : EntryConditions p profile base s) (frame : Frame s t (allowedWrites p s)) (i : Nat) (hi : i+2 ≤ (image profile).length) :
    mappedBytes (view p t) (base + BitVec.ofNat 64 i) 2 = halfAt profile i := by
  rw [mappedBytes_two, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [code_loaded e frame (i+1) (by omega), code_loaded e frame i (by omega)]
  rfl

private theorem site_geometry {site : Site} (member : site ∈ sites profile) :
    site.offset % 2 = 0 ∧ site.offset + 4 ≤ (image profile).length ∧
    (if isRVC (halfAt profile site.offset) then .F_RVC (halfAt profile site.offset)
      else .F_Base (halfAt profile (site.offset+2) ++ halfAt profile site.offset)) = site.encoding.fetchResult := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases profile <;> exact ⟨by decide, by decide, rfl⟩

theorem actual_fetch {p : Placement} {s t : RAMMachine} {base : Address} {site : Site}
    (e : EntryConditions p profile base s) (frame : Frame s t (allowedWrites p s)) (member : site ∈ sites profile)
    (pc : t.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset)) :
    (fetch ()).run t = .ok site.encoding.fetchResult t := by
  let ip := base + BitVec.ofNat 64 site.offset
  obtain ⟨even, bound, result⟩ := site_geometry member
  have baseEven := e.baseAligned
  have extent := e.codeExtent
  have limit : (image profile).length = 80 := by cases profile <;> decide
  have delta : 0x7b5c ≤ (jalOffset profile).toNat := by cases profile <;> decide
  have ipEven : Sail.BitVec.access ip 0 = 0#1 := by
    apply halfword_aligned_of_toNat
    rw [show ip = base + BitVec.ofNat 64 site.offset from rfl, offset_nat _ _ (by omega)]
    omega
  have ram := e.platform.fetchRAM t frame
  have two := fetch_bytes_from_RAM ip (ram site.offset 2 (.inl rfl) (by omega))
  rw [half_loaded e frame _ (by omega)] at two
  have four := fetch_bytes_from_RAM ip (ram site.offset 4 (.inr rfl) bound)
  have upper : ip + 2#64 = base + BitVec.ofNat 64 (site.offset+2) := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  have high := fetch_bytes_from_RAM ip (ram (site.offset+2) 2 (.inl rfl) (by omega))
  rw [half_loaded e frame _ (by omega), ← upper] at high
  rw [mappedBytes_four, half_loaded e frame _ (by omega), upper, half_loaded e frame _ (by omega)] at four
  have fetched := fetch_from_granules t ip (halfAt profile site.offset) (halfAt profile (site.offset+2))
    pc ipEven (e.platform.cpuProfile t frame).1 (fun _ => four) (fun _ => two) (fun _ _ => high)
  rwa [result] at fetched

theorem Replay.trans {base : Address} {s t u : RAMMachine} {m n : Nat}
    (a : Replay profile base s m t) (b : Replay profile base t n u) : Replay profile base s (m+n) u := by
  induction a with
  | done => simpa using b
  | step site member pc fetched decoded retired _ ih =>
    rw [Nat.succ_add]
    exact .step site member pc fetched decoded retired (ih b)

theorem ObservedReplay.replay {base : Address} {s t : RAMMachine} {trace : List Observation}
    (execution : ObservedReplay profile base s trace t) : Replay profile base s trace.length t := by
  induction execution with
  | done => exact .done _
  | step site member pc fetched decoded retired _ _ ih =>
    exact .step site member pc fetched decoded retired ih

theorem ObservedReplay.trans {base : Address} {s t u : RAMMachine} {a b : List Observation}
    (first : ObservedReplay profile base s a t) (second : ObservedReplay profile base t b u) :
    ObservedReplay profile base s (a ++ b) u := by
  induction first with
  | done => exact second
  | step site member pc fetched decoded retired effect _ ih =>
    exact .step site member pc fetched decoded retired effect (ih second)

theorem retire_observed_at {p : Placement} {initial s updated : RAMMachine} {base : Address} {site : Site}
    (e : EntryConditions p profile base initial) (frame : Frame initial s (allowedWrites p initial))
    (member : site ∈ sites profile) (pc : s.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
    (effect : (scalar site.scalar).run
      (put s .nextPC (base + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 site.encoding.width)) =
        .ok (.Retire_Success ()) updated)
    {ip : Address} (newPC : updated.regs.get? .nextPC = some ip) :
    ObservedReplay profile base s [observe site s (put updated .PC ip)] (put updated .PC ip) := by
  obtain ⟨comp, pad⟩ := e.platform.cpuProfile s frame
  have fetched := actual_fetch e frame member pc
  have decoded := decoded s comp pad member
  have retired : (retireDecoded execute site.encoding.width site.instr).run s =
      .ok true (put updated .PC ip) := by
    have getPC : (get_arch_pc ()).run s = .ok (base + BitVec.ofNat 64 site.offset) s :=
      run_read s .PC _ pc
    simp only [retireDecoded, run_bind, getPC, run_next_pc, scalar_of_site member, effect,
      run_tick _ _ newPC, run_pure]
  exact .step site member pc fetched decoded retired rfl (.done _)

theorem retire_with_observation {p : Placement} {initial s updated : RAMMachine} {base : Address} {site : Site}
    (e : EntryConditions p profile base initial) (frame : Frame initial s (allowedWrites p initial))
    (member : site ∈ sites profile) (pc : s.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
    (effect : (scalar site.scalar).run
      (put s .nextPC (base + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 site.encoding.width)) =
        .ok (.Retire_Success ()) updated)
    {ip : Address} (newPC : updated.regs.get? .nextPC = some ip)
    {event : Observation} (observed : observe site s (put updated .PC ip) = event) :
    ObservedReplay profile base s [event] (put updated .PC ip) :=
  observed ▸ retire_observed_at e frame member pc effect newPC

theorem retire_at {p : Placement} {initial s updated : RAMMachine} {base : Address} {site : Site}
    (e : EntryConditions p profile base initial) (frame : Frame initial s (allowedWrites p initial))
    (member : site ∈ sites profile) (pc : s.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
    (effect : (scalar site.scalar).run
      (put s .nextPC (base + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 site.encoding.width)) =
        .ok (.Retire_Success ()) updated)
    {ip : Address} (newPC : updated.regs.get? .nextPC = some ip) :
    Replay profile base s 1 (put updated .PC ip) :=
  (retire_observed_at e frame member pc effect newPC).replay

end Quic.TlsHash.RISCV64
