import Proofs.QuicCvPutRISCV64Entry
import Proofs.RISCV64WordRAM
import Proofs.QuicCvPutCopy

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

noncomputable section
namespace Quic.CvPut.RISCV64
open Sail.ConcurrencyInterfaceV1.PreSail
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)


set_option maxHeartbeats 1200000

def commonData := ((fixedWords false).take 11).flatMap (octets · 8)

theorem start {l s} (e : Loaded l s) (ok : requiredSize ≤ (key l s).capacity) :
    let k := key l s
    Trail l s (events k (gate ++ common)) (if k.server then 132 else 164)
      (read64 s k.role) 0x2c332e3120534c54 commonData := by
  have h12 := entryGate e
  dsimp only at h12
  rw [if_neg (show ¬(key l s).capacity < 154 from Nat.not_lt.mpr ok)] at h12
  have h16 := h12.seed e .at12
  have h20 := h16.word e ok .at16 rfl
  have h24 := h20.seed e .at20
  have h28 := h24.word e ok .at24 rfl
  have h32 := h28.seed e .at28
  have h36 := h32.update e .at32
  have h40 := h36.update e .at36
  have h44 := h40.update e .at40
  have h48 := h44.update e .at44
  have h52 := h48.update e .at48
  have h56 := h52.update e .at52
  have h60 := h56.word e ok .at56 rfl
  have h64 := h60.word e ok .at60 rfl
  have h68 := h64.word e ok .at64 rfl
  have h72 := h68.word e ok .at68 rfl
  have h76 := h72.word e ok .at72 rfl
  have h80 := h76.word e ok .at76 rfl
  have h84 := h80.word e ok .at80 rfl
  have h88 := h84.word e ok .at84 rfl
  have h92 := h88.seed e .at88
  have h96 := h92.update e .at92
  have h100 := h96.update e .at96
  have h104 := h100.update e .at100
  have h108 := h104.update e .at104
  have h112 := h108.update e .at108
  have h116 := h112.update e .at112
  have h120 := h116.update e .at116
  have h124 := h120.word e ok .at120 rfl
  have ready := selectRole e h124
  simp only [List.append_assoc,List.cons_append,List.nil_append] at ready
  dsimp only
  rw [events,List.map_append]
  exact ready

def contextWord (server : Bool) : Address :=
  if server then 0x2072657672657320 else 0x20746e65696c6320

theorem choose {l s} (e : Loaded l s) (ok : requiredSize ≤ (key l s).capacity) :
    let k := key l s
    Trail l s (events k (gate ++ common ++ (if k.server then serverPart else clientPart))) 192
      (read64 s k.role) (contextWord k.server) commonData := by
  have initial := start e ok
  dsimp only at initial ⊢
  unfold contextWord
  split
  · rename_i srv
    rw [if_pos srv] at initial
    have h132 := initial
    have h136 := h132.seed e .at132
    have h140 := h136.update e .at136
    have h144 := h140.update e .at140
    have h148 := h144.update e .at144
    have h152 := h148.update e .at148
    have h156 := h152.update e .at152
    have h160 := h156.update e .at156
    have h164 := h160.skip e
    simp only [List.append_assoc,List.cons_append,List.nil_append] at h164
    rw [events,List.map_append]
    exact h164
  · rename_i srv
    rw [if_neg srv] at initial
    have h164 := initial
    have h168 := h164.seed e .at164
    have h172 := h168.update e .at168
    have h176 := h172.update e .at172
    have h180 := h176.update e .at176
    have h184 := h180.update e .at180
    have h188 := h184.update e .at184
    have h192 := h188.update e .at188
    simp only [List.append_assoc,List.cons_append,List.nil_append] at h192
    rw [events,List.map_append]
    exact h192

def lead (k : Public) := gate ++ common ++ (if k.server then serverPart else clientPart) ++ rest.take 22

theorem emitText {l s} (e : Loaded l s) (ok : requiredSize ≤ (key l s).capacity) :
    let k := key l s
    Trail l s (events k (lead k)) 280 (read64 s k.role) 121 (header k.server) := by
  have h192 := choose e ok
  dsimp only at h192
  have h196 := h192.word e ok .at192 rfl
  have h200 := h196.seed e .at196
  have h204 := h200.update e .at200
  have h208 := h204.update e .at204
  have h212 := h208.update e .at208
  have h216 := h212.update e .at212
  have h220 := h216.update e .at216
  have h224 := h220.update e .at220
  have h228 := h224.update e .at224
  have h232 := h228.word e ok .at228 rfl
  have h236 := h232.seed e .at232
  have h240 := h236.update e .at236
  have h244 := h240.update e .at240
  have h248 := h244.update e .at244
  have h252 := h248.update e .at248
  have h256 := h252.update e .at252
  have h260 := h256.update e .at256
  have h264 := h260.update e .at260
  have h268 := h264.word e ok .at264 rfl
  have h272 := h268.seed e .at268
  have h280 := h272.separator e ok rfl
  dsimp only
  have content (srv : Bool) : commonData ++ octets (contextWord srv) 8 ++
      octets 0x6369666974726543 8 ++ octets 0x6669726556657461 8 ++ [121,0] =
      header srv := by cases srv <;> rfl
  rw [content] at h280
  unfold lead
  rw [events,List.map_append]
  simp only [List.append_assoc,List.cons_append,List.nil_append] at h280
  exact h280

end Quic.CvPut.RISCV64
