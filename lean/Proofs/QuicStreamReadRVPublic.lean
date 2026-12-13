import Proofs.QuicStreamReadRVRun

noncomputable section
namespace Quic.StreamRead.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

theorem loopPublic {l l' : Load .linuxRV} {s s' : Guest} (h : Loaded l s)
    (same : key l s = key l' s')
    (agreedMetadata : ∀ i, s.publicHeader i →
      metadata (read64 s) (key l s).arena i = metadata (read64 s') (key l s).arena i)
    (fits : destinationFits (key l s).values) (positive : 0 < (key l s).values.count)
    (queue : queueFits (key l s).values (key l s).queue)
    (bound : Word) (extent : (key l s).values.arenaExtent = bound.toNat + 16) :
    ∀ nleft (remaining link dst skip count : Word), remaining.toNat = nleft →
      Reaches (key l s) (metadata (read64 s) (key l s).arena) link.toNat remaining.toNat →
      loopTrace l s bound remaining link dst skip count =
        loopTrace l' s' bound remaining link dst skip count := by
  let k := key l s
  let k' := key l' s'
  have entry : l.actualEntry = l'.actualEntry := congrArg Public.entry same
  have arena : k.arena = k'.arena := congrArg Public.arena same
  have ext : k.values.arenaExtent = k'.values.arenaExtent := congrArg (fun k : Public => k.values.arenaExtent) same
  intro nleft
  induction nleft using Nat.strongRecOn with
  | ind nleft ih =>
    intro remaining link dst skip count remains reachable
    let len := read64 s (address k.arena (link.toNat+8))
    let len' := read64 s' (address k'.arena (link.toNat+8))
    let next := read64 s (address k.arena link.toNat)
    let next' := read64 s' (address k'.arena link.toNat)
    have headForm : headerTrace l s bound remaining link =
        [plain l.actualEntry 90 4] ++ (if link = 0 then [] else
        [plain l.actualEntry 94 4, plain l.actualEntry 98 4] ++ (if (link &&& 7#64) ≠ 0 then [] else
        [plain l.actualEntry 102 4] ++ (if bound < link then [] else
        [plain l.actualEntry 106 4, plain l.actualEntry 110 4,
          readAt l.actualEntry 114 4 (address k.arena (link.toNat+8)), plain l.actualEntry 118 2] ++
        (if len = 0 then [] else [plain l.actualEntry 120 4] ++
        (if bound - link < len then [] else [plain l.actualEntry 124 4] ++
        (if remaining < len then [] else [plain l.actualEntry 128 2, readAt l.actualEntry 130 4
          (address k.arena (link.toNat+0))])))))) := rfl
    have headForm' : headerTrace l' s' bound remaining link =
        [plain l'.actualEntry 90 4] ++ (if link = 0 then [] else
        [plain l'.actualEntry 94 4, plain l'.actualEntry 98 4] ++ (if (link &&& 7#64) ≠ 0 then [] else
        [plain l'.actualEntry 102 4] ++ (if bound < link then [] else
        [plain l'.actualEntry 106 4, plain l'.actualEntry 110 4,
          readAt l'.actualEntry 114 4 (address k'.arena (link.toNat+8)), plain l'.actualEntry 118 2] ++
        (if len' = 0 then [] else [plain l'.actualEntry 120 4] ++
        (if bound - link < len' then [] else [plain l'.actualEntry 124 4] ++
        (if remaining < len' then [] else [plain l'.actualEntry 128 2, readAt l'.actualEntry 130 4
          (address k'.arena (link.toNat+0))])))))) := rfl
    have sameArena : (key l s).arena = (key l' s').arena := arena
    rw [loopTrace.eq_1 l s bound remaining link dst skip count, loopTrace.eq_1 l' s' bound remaining link dst skip count, headForm, headForm']
    by_cases nil : link = 0
    · simp only [if_pos nil, entry]
    by_cases header : headerFits (key l s).values.arenaExtent link.toNat
    · have hdr' : headerFits k'.values.arenaExtent link.toNat := ext ▸ header
      have declaredPublic := h.provenance.metadataPublic fits positive queue _ _ reachable header
      have sameMeta := agreedMetadata _ declaredPublic
      have sameLen : len = len' := by
        apply BitVec.eq_of_toNat_eq
        have eq := congrArg Chunk.length sameMeta
        change len.toNat = (read64 s' (address k.arena (link.toNat+8))).toNat at eq
        rw [arena] at eq
        exact eq
      have sameNext : next = next' := by
        apply BitVec.eq_of_toNat_eq
        have eq := congrArg Chunk.next sameMeta
        change next.toNat = (read64 s' (address k.arena link.toNat)).toNat at eq
        rw [arena] at eq
        exact eq
      by_cases chk : chunkFits (key l s).values.arenaExtent link.toNat remaining.toNat
          (metadata (read64 s) (key l s).arena link.toNat)
      · have chk' : chunkFits (key l' s').values.arenaExtent link.toNat remaining.toNat
            (metadata (read64 s') (key l' s').arena link.toNat) := by
          rw [← same, ← sameMeta]
          exact chk
        have npos : 0 < len.toNat := chk.1
        have nle : len.toNat ≤ remaining.toNat := chk.2.1
        have small : (remaining-len).toNat < nleft := by
          rw [natSub _ _ nle, remains]
          omega
        have reached : Reaches k (metadata (read64 s) k.arena) next.toNat (remaining-len).toNat := by
          rw [natSub _ _ nle]
          exact Reaches.next reachable header chk
        let n := min count.toNat (len.toNat-skip.toNat)
        have rest := ih _ small (remaining-len) next (address dst n)
          (BitVec.ofNat 64 (skip.toNat-len.toNat)) (count-BitVec.ofNat 64 n) rfl reached
        have rawLen : read64 s (address (key l s).arena (link.toNat+8)) =
            read64 s' (address (key l' s').arena (link.toNat+8)) := sameLen
        have rawNext : read64 s (address (key l s).arena link.toNat) =
            read64 s' (address (key l' s').arena link.toNat) := sameNext
        simp only [if_neg nil, if_pos header, dif_pos chk, entry, arena, sameLen]
        rw [if_pos hdr', dif_pos chk']
        rw [rawLen, rawNext, sameArena]
        have tailEq := rest
        rw [sameLen, sameNext] at tailEq
        exact congrArg (List.append _) (congrArg (List.append _)
          (by simpa only [n, sameLen] using tailEq))
      · have chk' : ¬ chunkFits (key l' s').values.arenaExtent link.toNat remaining.toNat
            (metadata (read64 s') (key l' s').arena link.toNat) := by
          rw [← same, ← sameMeta]
          exact chk
        simp only [if_neg nil, if_pos header, dif_neg chk, entry, arena, sameLen]
        rw [if_pos hdr', dif_neg chk']
    · have hdr' : ¬ headerFits (key l' s').values.arenaExtent link.toNat := fun ok => header (ext.symm ▸ ok)
      have reject : ¬ ((link &&& 7#64) = 0 ∧ link ≤ bound) :=
        fun ok => header ((headerChecks extent).mpr ⟨nil, ok.1, ok.2⟩)
      by_cases mask : (link &&& 7#64) ≠ 0
      · simp only [if_neg nil, if_neg header, if_pos mask, entry, if_neg hdr']
      · have room : bound < link := BitVec.not_le.mp (fun le => reject ⟨Classical.not_not.mp mask, le⟩)
        simp only [if_neg nil, if_neg header, if_neg mask, if_pos room, entry, if_neg hdr']

theorem invocationPublic {l l' : Load .linuxRV} {s s' : Guest} (h : Loaded l s)
    (agree : Agree machine l s l' s') : invocationTrace l s = invocationTrace l' s' := by
  obtain ⟨same, agreedMetadata⟩ := agree
  change key l s = key l' s' at same
  let k := key l s
  let k' := key l' s'
  have entry : l.actualEntry = l'.actualEntry := congrArg Public.entry same
  have words {a a' : Word} (eq : a.toNat = a'.toNat) : a = a' := BitVec.eq_of_toNat_eq eq
  have start : capacityStart l s = capacityStart l' s' :=
    words (congrArg (fun k : Public => k.values.destinationStart) same)
  have ext : capacityExtent l s = capacityExtent l' s' :=
    words (congrArg (fun k : Public => k.values.destinationExtent) same)
  have cnt : capacityCount l s = capacityCount l' s' :=
    words (congrArg (fun k : Public => k.values.count) same)
  have high : highWord l s = highWord l' s' := words (congrArg (fun k : Public => k.queue.written) same)
  have low : lowWord l s = lowWord l' s' := words (congrArg (fun k : Public => k.queue.base) same)
  have head : headWord l s = headWord l' s' := words (congrArg (fun k : Public => k.queue.head) same)
  have off : offsetWord l s = offsetWord l' s' := words (congrArg (fun k : Public => k.values.offset) same)
  have ar : arenaExtentWord l s = arenaExtentWord l' s' :=
    words (congrArg (fun k : Public => k.values.arenaExtent) same)
  have cap : capacityTrace l s = capacityTrace l' s' := by
    simp only [capacityTrace, same, start, ext, cnt]
  have setup : setupTrace l s = setupTrace l' s' := by
    have folded (load : Load .linuxRV) (guest : Guest) :
        setupTrace load guest =
          let k := key load guest
          let count := capacityCount load guest
          let off := offsetWord load guest
          let arena := arenaExtentWord load guest
          let high := highWord load guest
          let low := lowWord load guest
          let avail := high - off
          let remaining := initialRemaining load guest
          [plain load.actualEntry 26 2, readAt load.actualEntry 28 2 (address k.request 0),
            readAt load.actualEntry 30 2 (address k.extents 0),
            readAt load.actualEntry 32 4 (address k.stream 96), plain load.actualEntry 36 4,
            plain load.actualEntry 40 4] ++
          if high >>> 62 ≠ 0 then [] else [plain load.actualEntry 44 4] ++
          if high < off then [] else [plain load.actualEntry 48 4, plain load.actualEntry 52 4] ++
          if avail < count then [] else
          [readAt load.actualEntry 56 4 (address k.stream 88), plain load.actualEntry 60 4] ++
          if off < low then [] else
          [plain load.actualEntry 64 4, plain load.actualEntry 68 2, plain load.actualEntry 70 4] ++
          if arena < remaining then [] else [plain load.actualEntry 74 2, plain load.actualEntry 76 4] ++
          if arena < 16 then [] else [plain load.actualEntry 80 4,
            readAt load.actualEntry 84 4 (address k.stream 72), plain load.actualEntry 88 2] := by
      simp only [setupTrace, address_zero, offsetWord, arenaExtentWord, highWord, lowWord, initialRemaining]
      rfl
    rw [folded l s, folded l' s']
    simp only [same, cnt, off, ar, high, low, entry, initialRemaining]
    rfl
  have valid : setupValid l s ↔ setupValid l' s' := by rw [setupFit l s, setupFit l' s', same]
  have rest : initialRemaining l s = initialRemaining l' s' := by unfold initialRemaining; rw [high, low, off]
  have sk : initialSkip l s = initialSkip l' s' := by unfold initialSkip; rw [low, off]
  have bd : initialBound l s = initialBound l' s' := by unfold initialBound; rw [ar]
  have dst : initialDst l s = initialDst l' s' := by unfold initialDst; rw [same, start]
  by_cases fit : destinationFits (key l s).values
  · have fit' : destinationFits (key l' s').values := by rw [← same]; exact fit
    by_cases zero : (key l s).values.count = 0
    · have zero' : (key l' s').values.count = 0 := by rw [← same]; exact zero
      simp only [invocationTrace, if_neg (not_not_intro fit), if_neg (not_not_intro fit'), if_pos zero, if_pos zero', cap, entry]
    have zero' : (key l' s').values.count ≠ 0 := by rw [← same]; exact zero
    by_cases check : setupValid l s
    · have check' := valid.mp check
      have reach : Reaches k (metadata (read64 s) k.arena) (headWord l s).toNat (initialRemaining l s).toNat := by
        rw [setupRemaining l s check]
        exact Reaches.head
      have tail := loopPublic h same agreedMetadata fit (Nat.pos_of_ne_zero zero) ((setupFit l s).mp check).1
        _ (setupBound l s check) _ _ (headWord l s) (initialDst l s) (initialSkip l s) (capacityCount l s) rfl reach
      simp only [invocationTrace, if_neg (not_not_intro fit), if_neg (not_not_intro fit'), if_neg zero, if_neg zero',
        if_pos check, if_pos check', cap, setup]
      rw [← bd, ← rest, ← head, ← dst, ← sk, ← cnt, tail]
    · have check' := fun yes => check (valid.mpr yes)
      simp only [invocationTrace, if_neg (not_not_intro fit), if_neg (not_not_intro fit'), if_neg zero, if_neg zero',
        if_neg check, if_neg check', cap, setup, entry]
  · have fit' : ¬ destinationFits (key l' s').values := by rw [← same]; exact fit
    simp only [invocationTrace, if_pos fit, if_pos fit', cap, entry]

theorem traceAgree : Pair machine Eq := by
  intro l s es t l' s' es' t' h h' run run' agree
  rw [(h.certified run).2.2, (h'.certified run').2.2]
  exact invocationPublic h agree

end Quic.StreamRead.RISCV64
