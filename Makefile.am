bin_PROGRAMS = pinsel
pinsel_SOURCES = pinsel.c
pinsel_CFLAGS = -std=gnu99 -Wall -Wextra -Wno-unused-parameter $(DEPS_CFLAGS)
pinsel_LDADD = $(DEPS_LIBS)

dist_man_MANS = pinsel.1
dist_doc_DATA = README.md
EXTRA_DIST = autogen.sh LICENSE pinsel-9999.ebuild

# Flags file for clangd and friends
compile_flags.txt:
	printf '%s\n' -std=gnu99 $(DEPS_CFLAGS) > $@

.PHONY: compile_flags.txt
