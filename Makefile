CC ?= cc
CFLAGS ?= -O3 -Wall -Wextra -pthread

UNAME_S := $(shell uname -s)
ifeq ($(UNAME_S),Darwin)
    SHLIB_EXT := dylib
    SHLIB_FLAGS := -dynamiclib
else
    SHLIB_EXT := so
    SHLIB_FLAGS := -shared -fPIC
endif

BIN_DIR := bin
SHLIBS := \
    $(BIN_DIR)/libspectral_resub_merge.$(SHLIB_EXT) \
    $(BIN_DIR)/libchromatic_unified.$(SHLIB_EXT) \
    $(BIN_DIR)/libfullchip_odc.$(SHLIB_EXT) \
    $(BIN_DIR)/libstream_exhaustive.$(SHLIB_EXT) \
    $(BIN_DIR)/libregion_resynth.$(SHLIB_EXT)

EXES := \
    $(BIN_DIR)/atgc_ring_engine \
    $(BIN_DIR)/farkas_syzygy_fast \
    $(BIN_DIR)/padic_aes_gf16_bench

all: $(BIN_DIR) $(SHLIBS) $(EXES)

$(BIN_DIR):
	mkdir -p $(BIN_DIR)

$(BIN_DIR)/libspectral_resub_merge.$(SHLIB_EXT): src/spectral_resub_merge_engine.c | $(BIN_DIR)
	$(CC) $(CFLAGS) $(SHLIB_FLAGS) -o $@ $< -lm

$(BIN_DIR)/libchromatic_unified.$(SHLIB_EXT): src/chromatic_unified_engine.c | $(BIN_DIR)
	$(CC) $(CFLAGS) $(SHLIB_FLAGS) -o $@ $< -lm

$(BIN_DIR)/libfullchip_odc.$(SHLIB_EXT): src/fullchip_odc_engine.c | $(BIN_DIR)
	$(CC) $(CFLAGS) $(SHLIB_FLAGS) -o $@ $<

$(BIN_DIR)/libstream_exhaustive.$(SHLIB_EXT): src/stream_exhaustive_engine.c | $(BIN_DIR)
	$(CC) $(CFLAGS) $(SHLIB_FLAGS) -o $@ $<

$(BIN_DIR)/libregion_resynth.$(SHLIB_EXT): src/region_resynth_engine.c | $(BIN_DIR)
	$(CC) $(CFLAGS) $(SHLIB_FLAGS) -o $@ $<

$(BIN_DIR)/atgc_ring_engine: src/atgc_ring_engine.c | $(BIN_DIR)
	$(CC) $(CFLAGS) -o $@ $<

$(BIN_DIR)/farkas_syzygy_fast: src/farkas_syzygy_fast.c | $(BIN_DIR)
	$(CC) $(CFLAGS) -o $@ $<

$(BIN_DIR)/padic_aes_gf16_bench: src/padic_aes_gf16_bench.c | $(BIN_DIR)
	$(CC) $(CFLAGS) -o $@ $<

clean:
	rm -rf $(BIN_DIR)

.PHONY: all clean
