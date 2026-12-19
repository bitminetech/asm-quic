import Expected.QuicTPReadLinked

namespace Quic.TPRead.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def word (a b c d : UInt8) : Nat :=
  a.toNat + 256 * (b.toNat + 256 * (c.toNat + 256 * d.toNat))

/-- Displacement relative to the call PC, including the five bytes skipped by CALL. -/
def displacement (p : Profile) (op : List UInt8) : Option Address :=
  match p, op with
  | .linuxX86, [0xe8,a,b,c,d] | .macosX86, [0xe8,a,b,c,d] | .windowsX86, [0xe8,a,b,c,d] =>
    some (5 + (BitVec.ofNat 32 (word a b c d)).signExtend 64)
  | .linuxArm, [a,b,c,d] | .macosArm, [a,b,c,d] | .windowsArm, [a,b,c,d] =>
    let w := word a b c d
    if w / 2^26 = 0x25 then some ((BitVec.ofNat 28 (w * 4)).signExtend 64) else none
  | .linuxRV, [a,b,c,d] =>
    let w := word a b c d
    let imm := (w / 2^31) * 2^20 + (w / 2^12 % 256) * 2^12 +
      (w / 2^20 % 2) * 2^11 + (w / 2^21 % 1024) * 2
    if w % 2^12 = 0xef then some ((BitVec.ofNat 21 imm).signExtend 64) else none
  | _, _ => none

def edgeOK (p : Profile) (target : Address) (e : Edge) : Bool :=
  e.call.length == p.callLength && !e.setup.isEmpty && !e.resume.isEmpty &&
    displacement p e.call == some (target - e.site)

def window (p : Profile) (e : Edge) : Bool :=
  let off := e.site.toNat - (linkMap p).entry.toNat
  let start := off - e.setup.length
  let finish := off + e.call.length
  let span := e.setup ++ e.call ++ e.resume
  decide ((linkMap p).entry.toNat + e.setup.length ≤ e.site.toNat) &&
    (sites p).contains start && (sites p).contains off && (sites p).contains finish &&
    (sites p).contains (finish + e.resume.length) &&
    ((image p).drop start).take span.length == span

def varintSite (p : Profile) (c : Child) : Bool :=
  (Vget.Registered.incoming p).any fun s =>
    c.entry.toNat + s.offset == c.edge.site.toNat && s.call == c.edge.call &&
      s.continuation == c.edge.resume.take s.continuation.length

def roster : Profile → List Callee
  | .linuxArm | .macosArm | .windowsArm => [.varint,.varint,.varint,.cid,.cid,.cid]
  | _ => [.varint,.varint,.varint,.cid,.copy,.cid,.cid]

theorem counts (p : Profile) :
    (linkMap p).incoming.length = 2 ∧ (linkMap p).nested.map Child.kind = roster p ∧
    ((linkMap p).incoming.map (·.site)).Nodup ∧
    ((linkMap p).nested.map (·.edge.site)).Nodup := by
  cases p <;> decide +kernel

theorem callers (p : Profile) :
    ∀ e ∈ (linkMap p).incoming, edgeOK p (linkMap p).entry e = true := by
  rw [← List.all_eq_true]
  cases p <;> decide +kernel

theorem children (p : Profile) :
    ∀ c ∈ (linkMap p).nested, edgeOK p c.entry c.edge = true ∧
      window p c.edge = true ∧ (c.kind = .varint → varintSite p c = true) := by
  have h : ((linkMap p).nested.all fun c =>
      edgeOK p c.entry c.edge && window p c.edge &&
        (decide (c.kind ≠ .varint) || varintSite p c)) = true := by
    cases p <;> decide +kernel
  intro c hc
  have fact := List.all_eq_true.mp h c hc
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at fact
  exact ⟨fact.1.1, fact.1.2, fun eq => fact.2.resolve_left (fun ne => ne eq)⟩

theorem relocated {p : Profile} {e : Edge} {dest : Address} (ok : edgeOK p dest e = true)
    (slide : Address) : ∃ d, displacement p e.call = some d ∧ (e.site + slide) + d = dest + slide := by
  simp only [edgeOK, Bool.and_eq_true, beq_iff_eq] at ok
  exact ⟨dest - e.site, ok.2, by bv_omega⟩

end Quic.TPRead.Registered
